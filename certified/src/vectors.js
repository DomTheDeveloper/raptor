// Local lists with path-dependent lengths. Prove shape and access safety
// first, then emit the existing scalar IR. No address arithmetic is needed.
const Vectors=(()=>{
'use strict';
const words=['list','snapshot','append','pop','replace','clear'];
const ops=new Set(words);
function parse(r,s){
 if(r.tok[1]==='.'&&['append','pop','clear','replace'].includes(r.tok[2])){
  s.name=r.name();r.need('.');s.k='vec';s.op=r.tok[r.pos++];r.need('(');
  if(s.op==='replace'){s.index=r.expr();r.need(',')}
  if(s.op==='append'||s.op==='replace')s.e=r.expr();
  r.need(')');return true;
 }
 const k=r.v;if(!ops.has(k))return false;
 r.pos++;s.k='vec';s.op=k;
 if(k==='list'||k==='snapshot'){
  s.name=r.name();
  if(k==='list'&&r.take(':')){   // list xs: int[100] = [] holds at most 100
   const t={};r.type(true,t);s.cap=Number(/\[(\d+)\]$/.exec(t.declaration||'')?.[1]||0);s.cells=t.cells;s.typed=true;
   if(t.inferred){delete s.cap;s.wide=true}
   else if(!s.cap||s.cap>1000000||t.record||t.declaration.startsWith('text'))r.bad(s.cap>1000000?'A list holds at most 1000000 elements.':'Write the most elements that the list holds, such as list xs: int[100] = [] or list xs: u8[100] = [].');
  }
  r.need('=');
  const at=r.pos;
  if(k==='list'&&r.take('[')){
   s.items=[];
   if(!r.take(']')){
    do{s.items.push(r.expr())}while(r.take(',')&&r.v!=='for');
    if(r.v!=='for')r.need(']');
   }
  }else s.from=r.name();
  // Any other value that is an array, such as f(n), xs[1:] or [x * x for x in xs].
  if(['for','(','['].includes(r.v)){r.pos=at;delete s.items;delete s.from;s.whole=r.expr();if(k==='snapshot'||!['do','call'].includes(s.whole.k))r.bad('Write a list of elements, the name of an array, or a call that returns one.');s.wide=true}
 }else{
  r.need('(');s.name=r.name();
  if(k==='replace'){r.need(',');s.index=r.expr()}
  if(k==='append'||k==='replace'){r.need(',');s.e=r.expr()}
  r.need(')');
 }
 return true;
}
// What an array holds before anything is put into it.
const blank=c=>!c||c.domain[0]<=0n&&c.domain[1]>=0n?0n:c.domain[0];
const len=e=>e?.k==='call'&&e.name==='len'&&e.args.length===1&&e.args[0].k==='name'?e.args[0].name:null;
const ispop=e=>e?.k==='call'&&e.name==='pop';
const holds=body=>body.some(s=>s.k==='vec'||ispop(s.e)||s.body&&holds(s.body)||s.yes&&(holds(s.yes)||holds(s.no))||s.arms?.some(a=>holds(a.body)));
// xs[i] = v on a list is replace(xs, i, v). One name in one function is one list.
function puts(body){
 const names=new Set(),each=(b,f)=>b.forEach(s=>{f(s);for(const x of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(x)each(x,f)});
 each(body,s=>{if(s.k==='vec'&&['list','snapshot','slice'].includes(s.op))names.add(s.name)});
 each(body,s=>{if(s.k==='put'&&names.has(s.name)){s.k='vec';s.op='replace';delete s.at}});
}
const join=(a,b)=>[Math.min(a[0],b[0]),Math.max(a[1],b[1])];
const merge=(a,b)=>new Map([...a].map(([k,r])=>[k,join(r,b.get(k))]));
const cap=1024;   // limit on scalar expansion, not on array storage
const maxRoom=1000000;
/* The same lists as arrays: one array of a fixed size and one length for each.
   The checks of an index, of pop and of append are then conditions on integers,
   so the prover and the machine in safety.js can answer them, also in a while loop.
   lower() is tried first, because the code it makes needs no checks at all. */
function arrays(fn,fail){
 const lists=new Map(),used=new Set(fn.params.map(p=>p.name)),visiting=new Set();let serial=0;
 const error=(kind,node,msg)=>fail(kind,node.line,msg);
 const num=(v,line)=>({k:'num',v:BigInt(v),line}),bin=(op,a,b,line)=>({k:'binary',op,a,b,line});
 const size=(a,line)=>a.size?{k:'name',name:a.size,line,as:'len('+a.name+')'}:{k:'call',name:'len',line,args:[{k:'name',name:a.name,line}]};
 // The other arrays of this function. A list can start as a copy of one.
 const others=new Map(fn.params.filter(p=>/^int\[/.test(p.type)).map(p=>[p.name,{name:p.name,room:Number(/\d+/.exec(p.type)[0]),cells:p.cells}]));
 (function find(b){for(const s of b){if(s.k==='array')others.set(s.name,{name:s.name,room:s.exact,cells:s.cells});for(const x of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(x)find(x)}})(fn.body);
 /* How long can a list get? At most as long as what it is ever filled with, and one more for
    every append in the whole run. Without a while loop the trips multiply. One list can be
    filled from another, also in a loop, so this repeats until no number rises. What still
    rises after a round for each list has no limit. A list of that size always has room. */
 const planner=typeof module!=='undefined'&&module.exports?require('./growth.js'):null;
 const ranges=planner?planner.analyze(fn):{bounds:new WeakMap(),reports:[]};
 const plans=planner?planner.schedules(fn,ranges):new Map();
 function settle(estimate){
  const grows=new Map();
  const known=name=>grows.get(name)??others.get(name)?.room??Infinity;
  // A candidate size for range(n) and while len(xs) < n. This is only
  // a storage choice. The prover still checks every append in a while.
  const high=e=>{
   if(e?.k==='num')return Number(e.v);
   if(e?.k==='name')return Number(fn.params.find(p=>p.name===e.name)?.domain?.[1]??Infinity);
   if(len(e))return known(len(e));
   if(e?.k==='call'&&['min','max'].includes(e.name))return Math[e.name](...e.args.map(high));
   return Infinity;
  };
  const iterations=s=>{
   if(!estimate||s.k!=='while')return Infinity;
   if(ranges.bounds.has(s))return ranges.bounds.get(s);
   const e=s.e;
   if(!['<','<='].includes(e.op)||!(s.counter||len(e.a)))return Infinity;
   const start=Number(s.counter?.start??0);
   if(!Number.isSafeInteger(start))return Infinity;
   return Math.max(0,high(e.b)-start+(e.op==='<='?1:0));
  };
  const round=()=>{
   const base=new Map(),more=new Map(),from=new Map(),mul=(a,b)=>a&&b?a*b:0;
   (function count(body,trips){for(const s of body){
    if(s.k==='vec'&&['list','snapshot','slice','copy'].includes(s.op))base.set(s.name,Math.max(base.get(s.name)||0,s.e?s.cap:s.from?known(s.from):s.items?.length||0));
    // A list that is declared in a loop starts again in each trip.
    if(s.k==='vec'&&['list','snapshot','slice'].includes(s.op))from.set(s.name,trips.length);
    if(s.k==='vec'&&['open','via','size'].includes(s.op))base.set(s.name,Infinity);
    if(s.k==='vec'&&s.op==='append')more.set(s.name,(more.get(s.name)||0)+trips.slice(from.get(s.name)||0).reduce(mul,1));
    const inner=s.k==='for'?[...trips,s.from?known(s.from):s.count]:s.k==='while'||s.k==='forever'?[...trips,iterations(s)]:trips;
    for(const b of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(b)count(b,inner);
   }})(fn.body,[]);
   return new Map([...base].map(([n,v])=>[n,v+(more.get(n)||0)]));
  };
  // Text and records keep their own names, and every list starts at 0.
  for(const n of round().keys())grows.set(n,0);
  for(let i=0;;i++){
   const next=round(),up=[...next].filter(([n,v])=>v>grows.get(n));if(!up.length)return grows;
   for(const [n,v] of up)grows.set(n,i>next.size?Infinity:v);
  }
 }
 const grows=settle(false),rooms=[...grows.values()].includes(Infinity)?settle(true):grows;
 // A local copy of a full int[] input may still need space to append.
 // User contracts and the fallback for unknown trip counts retain maxRoom.
 // Only extend an inferred local for a proved, representable finite bound.
 const roomOf=s=>{
  if(s.cap!==undefined)return s.cap;
  const plan=plans.get(s.name);
  if(plan && plan.initial!==undefined && plan.initial+plan.cmd.cost<=4000000)
   return Math.max(1,plan.initial+plan.cmd.cost);
  const n=grows.get(s.name);
  if(Number.isSafeInteger(n)&&n>=1&&n<=0x7fffffff)return n;
  const estimate=rooms.get(s.name);
  return Number.isSafeInteger(estimate)&&estimate<=4000000?Math.max(1,estimate):maxRoom;
 };
 const source=(name,node)=>lists.get(name)||others.get(name)||list(name,node);
 const list=(name,node)=>lists.get(name)||error('Name',node,'Declare list '+name+' before using it.');
 function expr(e){
  if(!e||typeof e!=='object')return e;
  const {line}=e;
  if(len(e)&&lists.has(len(e)))return size(lists.get(len(e)),line);
  if(e.k==='name'&&lists.has(e.name))error('Escape',e,'Select an element or take a snapshot. A local list cannot escape.');
  if(ispop(e))error('ListScope',e,'Bind a popped value using let v = pop(xs).');
  // A function gets the elements that the list has now. It cannot change how many there are.
  if(e.k==='call'&&!e.sound&&e.args.some(a=>a.k==='name'&&lists.has(a.name)))return {...e,args:e.args.map((a,i)=>a.whole&&lists.has(a.name)?{k:'name',line:a.line??line,name:change(a.name,a).name}:a.k==='name'&&lists.has(a.name)?{k:'part',line:a.line??line,name:(e.changes?.includes(i)?change(a.name,a):lists.get(a.name)).name,top:lists.get(a.name).size}:expr(a))};
  const out={...e};for(const k of ['a','b','index'])if(e[k])out[k]=expr(e[k]);
  if(e.args)out.args=e.args.map(expr);
  if(e.k==='index'&&lists.has(e.name))out.top=lists.get(e.name).size;
  return out;
 }
 const change=(name,node)=>{
  const a=list(name,node);
  if(a.frozen)error('Immutable',node,'A snapshot cannot be modified. Copy into a list first.');
  if(visiting.has(name))error('Immutable',node,'Traverse a snapshot before modifying the original list.');
  return a;
 };
 const resize=(a,e,line)=>({k:'set',line,name:a.size,e,quiet:true});
 const slot=(a,index,line)=>({k:'index',line,name:a.name,index,quiet:true});
 const put=(a,index,e,line)=>({k:'put',line,name:a.name,index,at:slot(a,index,line),e});
 // The elements of from go to a, as many as there are.
 const copy=(a,from,line,view)=>{
  const j='$at'+serial++,at={k:'name',name:j,line},body=[put(a,at,slot(from,at,line),line)];
  return [{k:'var',line,name:j,type:'int',declaration:'int',counts:true,quiet:true,e:num(0,line)},{k:'while',line,...(view?{view}:{}),tells:[bin('>=',at,num(0,line),line)],e:bin('<',at,size(from,line),line),body:[...body,{k:'set',line,name:j,e:bin('+',at,num(1,line),line),quiet:true}]}];
 };
 /* What holds in each trip of [... for ...]: the new list has at most one element for each trip
    so far, and as many as trips if nothing is left out. done is the number of trips. */
 const fills=into=>done=>{
  const {line}=into,n=size(list(into.name,into),line),t=done||{k:'trips',line};
  return [bin('>=',n,num(0,line),line),bin('>=',t,n,line),bin('>=',n,t,line)];
 };
 const demand=(code,say,e,line,counted)=>({k:'assert',bounds:true,line,code,say,e,...(counted||fn.granted?{counted:true}:{})});
 // Take the last element: the length falls, and what was behind it is the value.
 const take=(a,line)=>[resize(a,bin('-',size(a,line),num(1,line),line),line),slot(a,size(a,line),line)];
 const inner=body=>body.flatMap(statement);
 function statement(s){
  const {k,line}=s;
  if(['let','var','for','array'].includes(k)){if(lists.has(s.name))error('Duplicate',s,'This name already identifies a list.');used.add(s.name)}
  if(k==='vec'&&(s.op==='list'||s.op==='snapshot')){
   if(used.has(s.name)||lists.has(s.name))error('Duplicate',s,'Choose a distinct list name.');
   const from=s.from&&source(s.from,s),items=(s.items||[]).map(expr),most=grows.get(s.name);
   if(from && plans.has(s.name)){
    // Empty buffers still have one physical slot. Copies start at the
    // source's logical length, which can be strictly smaller than its room.
    const prior=plans.get(s.from);
    const bound=prior?.initial!==undefined?prior.initial+prior.cmd.cost:from.room;
    plans.get(s.name).initial=Math.min(from.room,bound);
   }
   const room=roomOf(s);
   if(s.op==='list'&&room<Math.max(items.length,0))error('Capacity',s,'More than '+room+' elements may be live in '+s.name+'.');
   const a={name:s.name,size:'$len_'+s.name,room:from&&!s.cap?Math.max(room,from.room):room,frozen:s.op==='snapshot'||!!s.frozen,cells:s.cells||from?.cells};a.counted=most<=a.room;lists.set(s.name,a);
   const out=[{k:'array',blank:true,grows:true,line,name:a.name,exact:a.room,type:'int['+a.room+']',declaration:(a.cells?.declaration||'int')+'[='+a.room+']',...(a.cells?{cells:a.cells}:{}),e:num(blank(a.cells),line)}];
   items.forEach((e,i)=>out.push(put(a,num(i,line),e,line)));
   if(from){
    const view=out[0].view={from:from.name,lo:num(0,line),stop:size(from,line)};
    if(from.room>a.room)out.push(demand('Capacity',s.name,bin('<=',size(from,line),num(a.room,line),line),line));
    out.push(...copy(a,from,line,view));
   }
   out.push({k:'var',line,name:a.size,type:'int',declaration:'int',domain:[0n,BigInt(a.room)],quiet:true,e:s.e?{...s.e,args:[...expr({...s.e,args:s.e.args.slice(0,-1)}).args,s.e.args.at(-1)]}:from?size(from,line):num(items.length,line)});
   return out;
  }
  if(k==='vec'&&s.op==='slice'){
   // The elements from place lo up to hi. A hi past the end means the end, as in Python.
   if(used.has(s.name)||lists.has(s.name))error('Duplicate',s,'Choose a distinct list name.');
   if(s.lo.k==='num'&&s.hi?.k==='num'&&s.lo.v>=s.hi.v&&s.hi.v>=0n)return statement({k:'vec',op:'list',line,name:s.name,items:[],cap:roomOf(s),cells:source(s.from,s).cells});   // nothing in it
   const from=source(s.from,s),begin=expr(s.lo),lo=['num','name'].includes(begin.k)?begin:{k:'name',name:'$start'+serial++,line},hi=s.hi&&expr(s.hi),end=hi?{k:'call',name:'min',line,args:[hi,size(from,line)]}:size(from,line),zero=e=>e.k==='num'&&e.v>=0n||e.k==='call'&&e.name==='max';
   const a={name:s.name,size:'$len_'+s.name,room:Math.max(from.room,roomOf(s)),frozen:false,cells:from.cells,counted:false},cells=a.cells?{cells:a.cells}:{};lists.set(s.name,a);
   // at goes through the places of from. So the index of a read is at, and that of a write is at - lo.
   const at='$at'+serial++,j={k:'name',name:at,line},first=lo.k==='num'&&!lo.v,stop=hi?{k:'name',name:'$stop'+serial++,line}:end;
   const view={from:from.name,lo,stop};   // what a view of these places needs, for the native code
   return [...lo!==begin?[{k:'let',line,name:lo.name,type:'int',declaration:'int',quiet:true,e:begin}]:[],...[begin,hi].filter(e=>e&&!zero(e)).map(e=>demand('OutOfBounds','a place in '+from.name,bin('>=',e,num(0,line),line),line)),
    ...hi?[{k:'let',line,name:stop.name,type:'int',declaration:'int',quiet:true,e:end}]:[],
    {k:'array',view,blank:true,grows:true,line,name:a.name,exact:a.room,type:'int['+a.room+']',declaration:(a.cells?.declaration||'int')+'[='+a.room+']',...cells,e:num(blank(a.cells),line)},
    {k:'var',line,name:at,type:'int',declaration:'int',counts:true,quiet:true,e:lo},
    {k:'while',line,view,tells:[bin('>=',j,lo,line)],e:bin('<',j,stop,line),body:[put(a,first?j:bin('-',j,lo,line),slot(from,j,line),line),{k:'set',line,name:at,e:bin('+',j,num(1,line),line),quiet:true}]},
    {k:'var',line,name:a.size,type:'int',declaration:'int',domain:[0n,BigInt(a.room)],quiet:true,e:first?stop:{k:'call',name:'max',line,args:[num(0,line),bin('-',stop,lo,line)]}}];
  }
  // A list of the caller: its storage is a parameter, and so is its length.
  if(k==='vec'&&s.op==='open'){
   const p=others.get(s.name),a={name:s.name,size:'$len_'+s.name,room:p.room,frozen:false,cells:p.cells,counted:false},e=expr(s.e);lists.set(s.name,a);
   return [{k:'var',line,name:a.size,type:'int',declaration:'int',domain:[0n,BigInt(a.room)],quiet:true,e}];
  }
  if(k==='vec'&&s.op==='freeze'){list(s.name,s).frozen=true;return []}
  if(k==='vec'){
   const a=change(s.name,s);
   if(s.op==='copy'){
    const from=source(s.from,s);if(from===a)return [];
    return [...from.room>a.room?[demand('Capacity',s.name,bin('<=',size(from,line),num(a.room,line),line),line)]:[],
     ...copy(a,from,line),resize(a,size(from,line),line)];
   }
   if(s.op==='append')return [demand('Capacity','append('+a.name+', ...)',bin('<',size(a,line),num(a.room,line),line),line,a.counted),put(a,size(a,line),expr(s.e),line),resize(a,bin('+',size(a,line),num(1,line),line),line)];
   if(s.op==='pop')return [demand('Empty','pop('+a.name+')',bin('>=',size(a,line),num(1,line),line),line),take(a,line)[0]];
   if(s.op==='via'||s.op==='size')return [resize(a,expr(s.e),line)];
   if(s.op==='clear')return [resize(a,num(0,line),line)];
   const index=expr(s.index);return [{k:'put',line,name:a.name,index,at:{k:'index',line,name:a.name,index:structuredClone(index),top:a.size},e:expr(s.e)}];
  }
  const handled=s.e?.k==='prop'&&ispop(s.e.a),call=handled?s.e.a:s.e;
  if(ispop(call)){
   if(call.args.length!==1||call.args[0].k!=='name'||!['let','var','set','match'].includes(k))error('ListScope',s,'Use let v = pop(xs) to remove and save the final integer.');
   const a=change(call.args[0].name,s),none=bin('<=',size(a,line),num(0,line),line),[less,last]=take(a,line);
   const auto={k:'empty',limit:1n,e:{k:'name',line,name:'pop('+a.name+')'},group:{line,used:false}};
   if(k==='match'){
    const yes=s.arms.find(x=>x.tag==='Ok'),no=s.arms.find(x=>x.tag==='Empty')||s.arms.find(x=>x.tag==='_');
    if(!yes||!no)error('Unhandled',s,'Handle each possible outcome.'+(no?'':' Missing EmptyError.'));
    return [{k:'if',line,auto:{...auto,how:'here'},e:none,yes:inner(no.body),no:[less,{k:'let',line:yes.line,name:yes.name,type:'int',declaration:'int',e:last},...inner(yes.body)]}];
   }
   if(handled&&!fn.maybe)error('TypeMismatch',s,'Propagation requires a Result return type.');
   if(handled)(fn.asked??=[]).push(auto.group);
   return [handled?{k:'if',line,auto:{...auto,how:'caller'},e:none,yes:[{k:'return',line,e:{k:'call',name:'error',line,args:[{k:'name',name:'Empty',line}]}}],no:[]}:
    demand('Empty','pop('+a.name+')',bin('>=',size(a,line),num(1,line),line),line),less,{...s,e:last}];
  }
  if(k==='set'&&lists.has(s.name))error('Immutable',s,'Modify a mutable list with append, pop, replace or clear.');
  if(k==='for'&&lists.has(s.from)){
   const a=lists.get(s.from),i='$at'+serial++,at={k:'name',name:i,line};
   const outer=visiting.has(s.from);visiting.add(s.from);const body=inner(s.body);if(!outer)visiting.delete(s.from);
   const {from,into,...rest}=s,all=fills(into);
   // One trip for each element, not for each place.
   if(a.room>16)return [{k:'var',line,name:i,type:'int',declaration:'int',counts:true,quiet:true,e:num(0,line)},{k:'while',line,...(s.hands?{hands:true}:{}),...into?{tells:[bin('>=',at,num(0,line),line),...all(at)]}:{},e:bin('<',at,size(a,line),line),
    body:[{k:'let',line,name:s.name,type:'int',declaration:'int',e:slot(a,at,line)},...body,{k:'set',line,name:i,e:bin('+',at,num(1,line),line),quiet:true}]}];
   return [{...rest,...into?{tells:all(null)}:{},start:0n,count:a.room,name:i,body:[{k:'if',line,e:bin('<',at,size(a,line),line),yes:[{k:'let',line,name:s.name,type:'int',declaration:'int',e:slot(a,at,line)},...body],no:[]}]}];
  }
  const out={...s};
  for(const x of ['e','index','at'])if(s[x]&&typeof s[x]==='object')out[x]=expr(s[x]);
  if(k==='put'&&lists.has(s.name))error('Immutable',s,'Modify a list element with replace.');
  if(s.tells)out.tells=s.tells.map(expr);
  if(s.into){
   const i=s.counter&&{k:'name',name:s.counter.name,line},from=s.since||num(0,line);delete out.into;delete out.since;
   if(s.k==='for')out.tells=fills(s.into)(null);
   else if(i&&(s.since||s.e.b?.k==='call'))out.tells=[bin('>=',i,expr(from),line),...fills(s.into)(from.k==='num'&&!from.v?i:bin('-',i,expr(from),line))];
  }
  if(s.keeps)out.keeps=s.keeps.map(c=>({...c,e:expr(c.e)}));
  if(s.decreases)out.decreases=s.decreases.map(expr);
  for(const x of ['body','yes','no'])if(s[x])out[x]=inner(s[x]);
  if(s.arms)out.arms=s.arms.map(a=>({...a,body:inner(a.body)}));
  return [out];
 }
 fn.body=inner(fn.body);fn.sugar=true;
 const all=[...lists.values()],peak=all.reduce((n,a)=>n+a.room,0);
 if(peak>4000000)error('Capacity',fn,'This function needs more than 4000000 list element slots.');
 fn.vectors={peak,...(ranges.reports.length?{ranges:ranges.reports}:{}),allocations:all.length,lengthCounters:all.length,selectors:0,transfers:0,arrays:true,lists:all.map(a=>({name:a.name,immutable:a.frozen,capacity:a.room,...(plans.has(a.name)?{growth:plans.get(a.name)}:{}),exitLength:[0,a.room]}))};
}
function lower(fn,fail){
 if(!holds(fn.body))return;
 const error=(kind,node,msg)=>fail(kind,node.line,msg);
 const unsupported=(s,msg)=>error('ListScope',s,msg);
 const lists=new Map(),inputs=new Map(fn.params.map(p=>[p.name,p])),ranges=new Map(),facts=new Map(),visiting=new Set();
 const definitions=new Set(inputs.keys());
 let work=0,budget=0,tmp=0;
 function collect(body,level){
  for(const s of body){
   if(s.k==='vec'&&(s.op==='list'||s.op==='snapshot')){
    if(level)unsupported(s,'Declare a list in the outer function block.');
    if(definitions.has(s.name))error('Duplicate',s,'Choose a distinct list name.');
    const id='$vec'+lists.size+'_';
    lists.set(s.name,{id,slots:0,length:id+'length',frozen:s.op==='snapshot',name:s.name});
    definitions.add(s.name);
   }else if(['let','var','for'].includes(s.k)){
    if(lists.has(s.name))error('Duplicate',s,'This name already identifies a list.');
    definitions.add(s.name);
   }
   if(s.body)collect(s.body,level+1);
   if(s.yes){collect(s.yes,level+1);collect(s.no,level+1)}
  }
 }
 collect(fn.body,0);
 if(fn.mode==='forever')unsupported(fn,'Move list operations to a helper that returns.');
 const bounds=(map,n,s)=>{
  if(!map.has(n))error('Name',s,'Declare list '+n+' before using it.');
  return map.get(n);
 };
 const update=(map,n,s,pair)=>{
  const a=lists.get(n);
  if(pair[1]>cap)error('Capacity',s,'More than '+cap+' elements may be live in '+n+'.');
  if(pair[0]<0)error('Empty',s,'The list '+n+' may be empty. Check its length first.');
  a.slots=Math.max(a.slots,pair[1]);map.set(n,pair);
 };
 const observe=(node,interval)=>facts.set(node,facts.has(node)?join(facts.get(node),interval):interval);
 const checkMutable=(n,s)=>{
  if(lists.get(n).frozen)error('Immutable',s,'A snapshot cannot be modified. Copy into a list first.');
  if(visiting.has(n))error('Immutable',s,'Traverse a snapshot before modifying the original list.');
 };
 const narrow=(pair,op,v)=>{
  let [lo,hi]=pair;
  if(op==='=='){lo=Math.max(lo,v);hi=Math.min(hi,v)}
  else if(op==='!='){if(lo===v)lo++;if(hi===v)hi--}
  else if(op==='<')hi=Math.min(hi,v-1);
  else if(op==='<=')hi=Math.min(hi,v);
  else if(op==='>')lo=Math.max(lo,v+1);
  else if(op==='>=')lo=Math.max(lo,v);
  return lo<=hi?[lo,hi]:pair;
 };
 const direct={'<':'<','>':'>','>=':'>=','<=':'<=','==':'==','!=':'!='};
 const flip={'<':'>','>':'<','>=':'<=','<=':'>=','==':'==','!=':'!='};
 const inv={'<':'>=','>':'<=','>=':'<','<=':'>','==':'!=','!=':'=='};
 function assumption(e){
  if(e.k!=='binary'||!direct[e.op])return;
  const lhs=e.b.k==='num',a=lhs?e.a:e.b,v=lhs?e.b:e.a;
  if(v.k!=='num'||v.v< -1000000n||v.v>1000000n)return;
  return [a,lhs?e.op:flip[e.op],Number(v.v)];
 }
 for(const p of fn.params)if(p.type==='int'){
  let [l,h]=p.domain||[];
  ranges.set(p.name,[l!==undefined&&l>=-1000000n&&l<=1000000n?Number(l):-Infinity,h!==undefined&&h>=-1000000n&&h<=1000000n?Number(h):Infinity]);
 }
 // Only function parameters and range iterators are used as immutable facts.
 // Term.prepare later validates these same preconditions.
 for(const s of fn.body){
  if(s.k!=='require')break;
  if(s.when)continue;   // no requirement, only what a halting claim is about
  const spec=assumption(s.e);if(!spec)continue;
  const [a,op,n]=spec;
  if(a.k==='name'&&ranges.has(a.name))ranges.set(a.name,narrow(ranges.get(a.name),op,n));
 }
 function refine(map,e,yes){
  if(e.k==='logic'){if((e.op==='and')===yes){refine(map,e.a,yes);refine(map,e.b,yes)}return}
  const spec=assumption(e);if(!spec)return;
  const [a,op,n]=spec,key=len(a);
  if(key&&map.has(key))map.set(key,narrow(map.get(key),yes?op:inv[op],n));
 }
 function interval(e,map){
  if(e.k==='num'&&e.v>=-1000000n&&e.v<=1000000n)return [Number(e.v),Number(e.v)];
  if(e.k==='name')return ranges.get(e.name);
  if(len(e)&&lists.has(len(e)))return bounds(map,len(e),e);
  if(e.k==='binary'&&['+','-'].includes(e.op)){
   const a=interval(e.a,map),b=interval(e.b,map);if(!a||!b)return;
   return e.op==='+'?[a[0]+b[0],a[1]+b[1]]:[a[0]-b[1],a[1]-b[0]];
  }
 }
 function index(node,n,e,map){
  const [lo,hi]=bounds(map,n,node);
  let r=interval(e,map);
  if(e.k==='binary'&&e.op==='-'&&len(e.a)===n&&e.b.k==='num'&&e.b.v>0n&&e.b.v<=BigInt(lo))
   r=[lo-Number(e.b.v),hi-Number(e.b.v)];
  else if(!r||r[0]<0||r[1]>=lo||!r.every(Number.isSafeInteger))
   error('OutOfBounds',node,'Cannot prove this index belongs to '+n+' on every path. Check its length or constrain the index.');
  observe(node,r);
 }
 function scan(e,map){
  if(!e)return;
  if(len(e)&&lists.has(len(e))){observe(e,bounds(map,len(e),e));return}
  if(e.k==='index'&&lists.has(e.name)){index(e,e.name,e.index,map);return}
  if(e.k==='name'&&lists.has(e.name))error('Escape',e,'Select an element or take a snapshot. A local list cannot escape.');
  if(ispop(e))unsupported(e,'Bind a popped value using let v = pop(xs).');
  if(e.k==='call'&&e.name===fn.name)unsupported(e,'Move recursion to a separate helper.');
  if(e.k==='call'&&e.args.some(a=>a.k==='name'&&lists.has(a.name)))unsupported(e,'The arrays below pass a list to a function.');
  scan(e.a,map);
  if(e.k==='logic'){map=new Map(map);refine(map,e.a,e.op==='and')}
  scan(e.b,map);scan(e.index,map);
  for(const a of e.args||[])scan(a,map);
 }
 function walk(body,start){
  let map=new Map(start);
  for(const s of body){
   if(++work>100000)error('Budget',s,'List capacity analysis exceeded the transfer budget.');
   const {k,name,op}=s;
   if(k==='vec'&&(op==='list'||op==='snapshot')){
    let pair;if(s.from)pair=bounds(map,s.from,s);
    else{for(const e of s.items)scan(e,map);pair=[s.items.length,s.items.length]}
    update(map,name,s,pair);continue;
   }
   if(k==='vec'||ispop(s.e)){
    let target=name,method=op;
    if(k!=='vec'){
     if(!['let','var','set'].includes(k)||s.e.args.length!==1||s.e.args[0].k!=='name')
      unsupported(s,'Use let v = pop(xs) to remove and save the final integer.');
     method='pop';target=s.e.args[0].name;
    }
    const [l,h]=bounds(map,target,s);checkMutable(target,s);
    if(method==='append'){scan(s.e,map);observe(s,[l,h]);update(map,target,s,[l+1,h+1])}
    else if(method==='pop'){update(map,target,s,[l-1,h-1]);observe(s,[l-1,h-1])}
    else if(method==='clear')update(map,target,s,[0,0]);
    else if(method==='replace'){index(s,target,s.index,map);scan(s.e,map)}
    else unsupported(s,'Unknown list operation.');
    continue;
   }
   if(k==='if'){
    scan(s.e,map);const a=new Map(map),b=new Map(map);
    refine(a,s.e,true);refine(b,s.e,false);
    map=merge(walk(s.yes,a),walk(s.no,b));continue;
   }
   if(k==='for'){
    let lo=s.count,hi=lo;const vector=lists.has(s.from);
    if(vector){
     if(visiting.has(s.from))unsupported(s,'Use a snapshot for a second traversal of the same list.');
     [lo,hi]=bounds(map,s.from,s);visiting.add(s.from);observe(s,[lo,hi]);
    }else if(s.from){
     const a=inputs.get(s.from);
     if(!a||a.type==='int'||a.type==='text')unsupported(s,'A source collection must have a finite maximum length.');
     hi=Number(a.type.match(/\d+/)[0]);lo=a.exact?hi:0;
    }
    if(hi===0)unsupported(s,'Remove the empty loop or populate its source first.');
    if(ranges.has(name))error('Duplicate',s,'Choose a fresh iterator name.');
    let current=map,exit=lo?null:map;
    for(let i=0;i<hi;i++){
     if(!s.from){
      const j=s.start+BigInt(i);
      if(j>=-1000000n&&j<=1000000n)ranges.set(name,[Number(j),Number(j)]);else ranges.delete(name);
     }
     current=walk(s.body,current);
     if(i+1>=lo)exit=exit?merge(exit,current):current;
    }
    if(vector)visiting.delete(s.from);
    ranges.delete(name);map=exit;continue;
   }
   if(!['let','var','set','print','return','require','ensure'].includes(k))
    unsupported(s,'Use finite for loops, assignments and if blocks in list functions. Move other effects to a helper.');
   if(k==='set'&&lists.has(name))error('Immutable',s,'Modify a mutable list with append, pop, replace or clear.');
   scan(s.e,map);
  }
  return map;
 }
 const final=walk(fn.body,new Map());
 const peak=Array.from(lists.values()).reduce((v,a)=>v+a.slots,0);
 if(peak>4096)error('Capacity',fn,'This function needs more than 4096 list element slots.');
 function emit(body){
  const out=[];
  for(const s of body){
   const line=s.line;
   const num=v=>({k:'num',v:BigInt(v),line}),id=name=>({k:'name',name,line});
   const bin=(op,a,b)=>({k:'binary',op,a,b,line});
   const assign=(name,e,k='set')=>({k,name,line,e,...(k==='set'?{}:{type:'int'})});
   const fresh=()=>'$item'+tmp++;
   const branch=(e,yes)=>({k:'if',e,yes,no:[],line});
   const slot=(a,i)=>a.id+i;
   function select(a,e,[l,h],store){
    budget+=h-l+1;if(budget>16384)error('Budget',s,'Index dispatch exceeds the inlining budget.');
    if(l===h){
     if(store)out.push(assign(slot(a,l),store));else return id(slot(a,l));
     return;
    }
    const key=fresh(),v=fresh();
    out.push(assign(key,e,'let'));
    if(store)out.push(assign(v,store,'let'));
    else out.push(assign(v,id(slot(a,l)),'var'));
    for(let i=store?l:l+1;i<=h;i++)out.push(branch(bin('==',id(key),num(i)),[store?assign(slot(a,i),id(v)):assign(v,id(slot(a,i)))]));
    return id(v);
   }
   function rewrite(e){
    if(!e)return e;
    if(len(e)&&lists.has(len(e))){
     const r=facts.get(e);
     return r&&r[0]===r[1]?num(r[0]):id(lists.get(len(e)).length);
    }
    if(e.k==='index'&&lists.has(e.name))return select(lists.get(e.name),rewrite(e.index),facts.get(e));
    if(e.k==='binary'||e.k==='logic')return {...e,a:rewrite(e.a),b:rewrite(e.b)};
    if(e.k==='call')return {...e,args:e.args.map(rewrite)};
    if(e.k==='index')return {...e,index:rewrite(e.index)};
    if(e.k==='prop')return {...e,a:rewrite(e.a)};
    return e;
   }
   const a=lists.get(s.name);
   if(s.k==='vec'&&['list','snapshot'].includes(s.op)){
    const b=s.from?lists.get(s.from):null;
    // Only live elements are read by the source program. All backing
    // slots start initialized, including gaps after a conditional append.
    for(let i=0;i<a.slots;i++){
     let value=num(0);
     if(b&&i<b.slots)value=id(slot(b,i));
     else if(!b&&i<s.items.length)value=rewrite(s.items[i]);
     out.push(assign(slot(a,i),value,a.frozen?'let':'var'));
    }
    out.push(assign(a.length,b?id(b.length):num(s.items.length),a.frozen?'let':'var'));continue;
   }
   if(s.k==='vec'){
    if(s.op==='append'){
     select(a,id(a.length),facts.get(s),rewrite(s.e));
     out.push(assign(a.length,bin('+',id(a.length),num(1))));
    }else if(s.op==='pop')out.push(assign(a.length,bin('-',id(a.length),num(1))));
    else if(s.op==='clear')out.push(assign(a.length,num(0)));
    else select(a,rewrite(s.index),facts.get(s),rewrite(s.e));
    continue;
   }
   if(ispop(s.e)){
    const b=lists.get(s.e.args[0].name);
    out.push(assign(b.length,bin('-',id(b.length),num(1))));
    out.push({...s,e:select(b,id(b.length),facts.get(s))});continue;
   }
   if(s.k==='for'&&lists.has(s.from)){
    const src=lists.get(s.from),[l,h]=facts.get(s),iter=fresh();
    // Create a guarded scalar lookup in the loop body.
    const at=out.length;
    const val=select(src,id(iter),[0,h-1]);
    const lookup=out.splice(at);
    const inside=[...lookup,assign(s.name,val,'let'),...emit(s.body)];
    out.push({k:'for',line,start:0n,count:h,name:iter,body:l===h?inside:[branch(bin('<',id(iter),id(src.length)),inside)]});
    continue;
   }
   const copy={...s};
   if(s.e)copy.e=rewrite(s.e);
   if(s.yes){copy.yes=emit(s.yes);copy.no=emit(s.no)}
   if(s.body)copy.body=emit(s.body);
   out.push(copy);
  }
  return out;
 }
 fn.body=emit(fn.body);
 fn.vectors={peak,allocations:lists.size,lengthCounters:lists.size,selectors:budget,transfers:work,
   lists:Array.from(lists.values(),a=>({name:a.name,immutable:a.frozen,capacity:a.slots,exitLength:final.get(a.name)}))};
}
return {words,parse,lower,arrays,holds,puts};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Vectors;
