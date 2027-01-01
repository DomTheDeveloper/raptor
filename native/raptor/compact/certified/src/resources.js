/* Allocate local integer cells by inferred last use. Source names and aliases
   never become addresses. Each statement evaluates its operands before it
   commits its result. A parallel group is one indivisible liveness boundary. */
const Resources=(()=>{
'use strict';
const retired=new Set(['free','borrow','borrow_mut','release','arena','stack']);
const words=['cell','ref','null','load','store','lock','unlock','parallel',...retired];
const effects=new Set(words.filter(w=>!['null','load'].includes(w)));
function parse(r,s,child){
 const k=r.v;
 if(!effects.has(k)||retired.has(k)&&!/^\w/.test(r.tok[r.pos+1]||''))return false;   // stack = [] is a variable
 r.pos++;s.k=k;
 if(k==='lock'||k==='unlock'||k==='stack'||k==='arena'){
  s.n=r.num();
  if(k==='lock'&&r.take(':')){r.end();s.body=child()}
 }else if(k==='parallel'){
  r.need(':');r.end();s.body=child();
 }else if(k==='store'){
  r.need('(');s.name=r.name();r.need(',');s.e=r.expr();r.need(')');
 }else{
  s.name=r.name();
  if(k==='cell'){if(r.take('='))s.e=r.expr()}
  else if(['ref','borrow','borrow_mut'].includes(k)){
   r.need('=');s.source=r.take('null')?'null':r.name();
  }
 }
 return true;
}
function descend(body,visit){
 for(const s of body){
  visit(s);
  if(s.yes){descend(s.yes,visit);descend(s.no,visit)}
  if(s.body)descend(s.body,visit);
  for(const a of s.arms||[])descend(a.body,visit);
 }
}
function walk(e,visit){
 if(!e)return;
 visit(e);walk(e.a,visit);walk(e.b,visit);walk(e.index,visit);
 for(const a of e.args||[])walk(a,visit);
}
function hasCall(e){
 let found=false;
 walk(e,x=>{if(x.k==='call'&&x.name!=='load')found=true});
 return found;
}
// This audit ignores the allocator's free list. The overlap at a birth
// witnesses a lower bound on the number of slots for the published intervals.
// This counts integer slots, not bytes in a variable-size integer payload.
function audit(report){
 const t=report?.lifetimes;
 if(!Array.isArray(t)||report.cells!==t.length||!Number.isSafeInteger(report.peak)||report.peak<0)return false;
 const names=new Set();let need=0;
 for(const a of t){
  if(!Number.isSafeInteger(a.start)||!Number.isSafeInteger(a.end)||a.start<1||a.start>a.end||
     !Number.isSafeInteger(a.slot)||a.slot<0||a.slot>=report.peak||!Array.isArray(a.aliases))return false;
  for(const id of [a.name,...a.aliases]){
   if(typeof id!=='string'||names.has(id))return false;
   names.add(id);
  }
  let alive=0;
  for(const b of t){
   if(b.start<=a.start&&a.start<=b.end){
    alive++;
    if(b!==a&&b.slot===a.slot)return false;
   }
  }
  need=Math.max(need,alive);
 }
 return need===report.peak&&report.reused===t.length-need;
}
const retiredMessage='Raptor infers lifetimes, shared accesses and storage requirements. Remove this manual memory directive.';
function lower(fn,fail){
 let special=false;
 const bad=(code,s,msg)=>fail(code,s.line,msg);
 descend(fn.body,s=>{
  if(retired.has(s.k))bad('ManagedMemory',s,retiredMessage);
  if(effects.has(s.k))special=true;
 });
 if(!special)return;
 const names=new Set(fn.params.map(p=>p.name)),handles=new Map(),roots=[],out=[];
 const locks=[],ranks=new Set();
 let groups=0,securedGroups=0,lockCount=0;
 function fresh(s){
  if(handles.has(s.name)||names.has(s.name))bad('Duplicate',s,'Use one declaration per name.');
 }
 function touch(name,s,at,read){
  const root=handles.get(name);
  if(!root)bad('Name',s,'Declare '+name+' before using it.');
  if(read&&!root.initialized)bad('Uninitialized',s,'Initialize '+name+' before reading it.');
  root.end=Math.max(root.end,at);root.to=Math.max(root.to,s.line);
  return root;
 }
 // Emit virtual cell IDs first. Reusing a physical slot cannot affect
 // dependence checks because all checks compare virtual identities.
 function rewrite(e,at,reads=null){
  if(!e)return;
  if(e.k==='call'&&e.name==='load'){
   if(e.args.length!==1||e.args[0].k!=='name')bad('TypeMismatch',e,'load requires a named reference.');
   const p=touch(e.args[0].name,e,at,true);
   if(reads)reads.push(p);
   e.k='name';e.name=p.id;delete e.args;return;
  }
  if(reads&&!(e.k==='num'||e.k==='name'||e.k==='binary'&&['+','-','*'].includes(e.op)))
   bad('ParallelEffect',e,'A lane accepts only integers, loads, sums, differences and products.');
  if((e.k==='index'||e.k==='name')&&handles.has(e.name))
   bad('Escape',e,'Local handles cannot be copied as values. Use load('+e.name+') to copy the integer.');
  if(e.k==='call'&&e.name===fn.name)bad('ResourceScope',e,'Move recursion to a pure helper outside the local cell scope.');
  rewrite(e.a,at,reads);rewrite(e.b,at,reads);rewrite(e.index,at,reads);
  for(const a of e.args||[])rewrite(a,at,reads);
 }
 function acquire(stack,s){
  if(stack.length&&s.n<=stack.at(-1))
   bad('Deadlock',s,'Lock '+s.n+' must rank above '+stack.at(-1)+'. Acquire locks in strictly increasing order.');
  stack.push(s.n);ranks.add(s.n);lockCount++;
 }
 function prepareStore(s,at,reads){
  const dest=touch(s.name,s,at,false);
  rewrite(s.e,at,reads);
  return {dest,reads,op:{k:'set',name:dest.id,line:s.line,e:s.e}};
 }
 function commutes(lane){
  const {dest,reads,op:{e}}=lane;
  // Under a shared lock, updates x := x + delta or x := x - delta
  // commute in Z when delta does not depend on any concurrent write.
  const old=x=>x?.k==='name'&&x.name===dest.id;
  return e.k==='binary'&&((old(e.a)&&['+','-'].includes(e.op))||(old(e.b)&&e.op==='+'))&&
   reads.filter(p=>p===dest).length===1;
 }
 function parallel(s,at){
  if(locks.length)bad('LockState',s,'Release caller locks before starting a parallel group.');
  if(s.body.length<2||s.body.length>16)bad('ParallelEffect',s,'A group has 2 to 16 lanes.');
  const lanes=[];
  for(let st of s.body){
   const held=[];
   while(st.k==='lock'){
    acquire(held,st);
    if(st.body?.length!==1)bad('ParallelEffect',st,'Each lock section contains exactly one nested lock or store.');
    st=st.body[0];
   }
   if(st.k!=='store')bad('ParallelEffect',st,'A parallel lane must store one integer.');
   // Initialization facts are frozen until the whole group has been checked.
   const lane=prepareStore(st,at,[]);
   lane.op.locks=held;
   for(const prev of lanes){
    if(prev.dest!==lane.dest&&!prev.reads.includes(lane.dest)&&!lane.reads.includes(prev.dest))continue;
    if(!held.some(n=>prev.op.locks.includes(n)))
     bad('DataRace',st,'This update conflicts with line '+prev.op.line+'. Use separate cells or a common ranked lock.');
    if(prev.dest!==lane.dest||!commutes(prev)||!commutes(lane))
     bad('OrderDependent',st,'The final value could depend on lane order. Use commuting increments or sequence these stores.');
   }
   lanes.push(lane);
  }
  ++groups;
  if(lanes.some(l=>l.op.locks.length))++securedGroups;
  for(const {dest,op} of lanes){dest.initialized=true;out.push({...op,parallel:groups})}
 }
 for(let i=0;i<fn.body.length;i++){
  const s=fn.body[i],{k,name,line}=s,at=i*2;
  if(locks.length&&(k==='print'||hasCall(s.e)))bad('LockState',s,'Release locks before calls and output.');
  if(k==='cell'){
   fresh(s);rewrite(s.e,at);
   const p={id:'$virtual'+roots.length,name,aliases:[],initialized:!!s.e,from:line,to:line,start:at+1,end:at+1};
   roots.push(p);handles.set(name,p);
   // A placeholder is unreachable by load until a definite store.
   out.push({k:'var',type:'int',name:p.id,line,e:s.e||{k:'num',line,v:0n}});
  }else if(k==='ref'){
   fresh(s);
   if(s.source==='null')bad('NullPointer',s,'Bind the reference to a live cell.');
   const p=touch(s.source,s,at,false);
   handles.set(name,p);p.aliases.push(name);
  }else if(k==='store'){
   const {dest,op}=prepareStore(s,at,null);dest.initialized=true;out.push(op);
  }else if(k==='parallel')parallel(s,at);
  else if(k==='lock'){
   if(s.body)bad('ResourceScope',s,'An indented lock section belongs inside parallel.');
   acquire(locks,s);
  }else if(k==='unlock'){
   if(locks.at(-1)!==s.n)bad('LockState',s,'Release the most recently acquired lock first.');
   locks.pop();
  }else{
   if(!['let','var','set','return','require','ensure','print'].includes(k))
    bad('ResourceScope',s,'Local cell lifetimes are straight-line. Move branches and loops to a pure helper.');
   if(k==='var'||k==='let'){fresh(s);names.add(name)}
   if(k==='return'&&i+1!==fn.body.length)bad('Unreachable',s,'Complete the resource scope before returning.');
   if(k==='set'&&handles.has(name))bad('Ownership',s,'Use store to update a cell.');
   rewrite(s.e,at);out.push(s);
  }
 }
 if(locks.length)bad('LockState',fn.body.at(-1),'Release lock '+locks.at(-1)+' before returning.');
 // Interval coloring. A new slot becomes necessary only when all prior slots
 // are occupied. A slot can be reused in the statement reading its old value.
 const end=[],map=new Map(),lifetimes=[];
 for(const p of roots){
  let slot=end.findIndex(last=>last<p.start);
  if(slot<0)slot=end.length;
  end[slot]=p.end;map.set(p.id,'$cell'+slot);
  const {name,aliases,from,to,start}=p;
  lifetimes.push({name,aliases,slot,from,to,start,end:p.end});
 }
 const declared=new Set();
 for(const s of out){
  walk(s.e,x=>{if(x.k==='name'&&map.has(x.name))x.name=map.get(x.name)});
  if(map.has(s.name)){
   s.name=map.get(s.name);
   if(s.k==='var'){
    if(declared.has(s.name)){s.k='set';delete s.type}
    else declared.add(s.name);
   }
  }
 }
 fn.body=out;
 fn.resources={peak:end.length,cells:roots.length,reused:roots.length-end.length,lifetimes,
  groups,securedGroups,lockCount,locks:[...ranks].sort((a,b)=>a-b)};
 if(!audit(fn.resources))fail('Internal',fn.line,'Cell lifetime audit failed.');
}
function finish(fns,limit,fail){
 if(limit!==null&&limit!==undefined)fail('ManagedMemory',1,retiredMessage);
 const depths=new Map();
 for(const f of fns){
  let frames=1;
  const count=e=>{if(e.k==='call'&&depths.has(e.name))frames=Math.max(frames,1+depths.get(e.name))};
  descend(f.body,s=>{walk(s.e,count);walk(s.index,count)});
  f.frames=frames;depths.set(f.name,frames);
  const a=f.resources;
  const qty=(n,unit)=>n+' '+unit+(n===1?'':'s');
  if(a){
   f.proofs.push('Storage · '+qty(a.cells,'cell declaration')+' · '+qty(a.peak,'slot')+' at peak · '+qty(a.reused,'reuse')+' after last use.');
   if(a.groups)f.proofs.push('Concurrency · '+qty(a.groups,'group')+' with disjoint accesses or locked commuting increments · '+qty(a.securedGroups,'group')+' with locks.');
   if(a.lockCount)f.proofs.push('Locks · '+qty(a.lockCount,'acquisition')+' with strictly increasing ranks and balanced releases.');
  }
  // Calls inside an expression nest as deep as the input asks for.
  if(f.deep)f.frames=null;
  f.proofs.push(fns.some(x=>x.deep&&depths.has(x.name))?'Stack · Recursive calls use the machine stack. When it is full, the program stops with HostLimitError.':'Stack · At most '+qty(frames,'simultaneous source call frame')+'.');
 }
}
return {words:words.filter(w=>!retired.has(w)),parse,lower,finish,audit};
})();
if(typeof module!=='undefined')module.exports=Resources;
