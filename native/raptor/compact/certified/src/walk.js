/* Follow a function with ranges instead of numbers. Each variable holds a range
   lo..hi. A loop is followed trip by trip until no value can take another trip, so
     while left > 0: sum += left % 10 and left = left / 10
   from left <= 999999 ends after 6 trips, with sum <= 54.
   A loop with too many trips is cut short. Then a value also carries how far it is
   from where it stood when the trip began. If one trip adds 0 to 3 and there are at
   most 1000 trips, all of them together add 0 to 3000. A range always holds every value that a real run
   can have there, so what fits here fits in every run. */
const Walk=(()=>{
'use strict';
const limits={trips:5000,work:120000};
class GiveUp extends Error{}
const low=(a,b)=>a===null||b===null?null:a<b?a:b,high=(a,b)=>a===null||b===null?null:a>b?a:b;
const Z=(lo=null,hi=null,nz=false)=>({t:'int',lo,hi,nz:nz||lo!==null&&lo>0n||hi!==null&&hi<0n,errs:[]});
/* far maps a place, x at the start of a trip, to lo..hi: this value is x plus something in lo..hi. */
const shifted=(far,lo,hi)=>{const out=new Map();for(const [k,[a,b]] of far)out.set(k,[a===null||lo===null?null:a+lo,b===null||hi===null?null:b+hi]);return out};
const carry=(v,far)=>{if(far?.size)v.far=far;return v};
function unite(a,b){
 if(!a||!b)return a||b;
 let far;if(a.far&&b.far){far=new Map();for(const [k,[l,h]] of a.far){const o=b.far.get(k);if(o)far.set(k,[low(l,o[0]),high(h,o[1])])}}
 return carry(Z(low(a.lo,b.lo),high(a.hi,b.hi),a.nz&&b.nz),far);
}
const inverse={'<':'>=','<=':'>','>':'<=','>=':'<','==':'!=','!=':'=='};
const same=(a,b)=>a.lo===b.lo&&a.hi===b.hi&&a.nz===b.nz&&(a.far?.size||0)===(b.far?.size||0)&&[...a.far||[]].every(([k,[l,h]])=>{const o=b.far.get(k);return o&&o[0]===l&&o[1]===h});
function writes(body,out=new Set()){
 for(const s of body){
  if(s.k==='set'||s.k==='put')out.add(s.name);
  for(const i of s.e?.changes||[])out.add(s.e.args[i].name);
  for(const b of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(b)writes(b,out);
 }
 return out;
}
/* math(a, b, op) is the range rule of the checker. output(name) is a function that
   was checked before. Returns null if the function has something else in it. */
function walk(fn,body,decl,output,math,spans,widenOuter=false){
 let work=0;const fits=new Map(),safe=new Map(),holds=new Map(),ran=new Set();
 let mute=0,serial=0,deep=0;   // While mute, a pass only looks for limits.
 const mark=(map,key,ok)=>mute||map.set(key,(map.get(key)??true)&&ok);
 const spot=s=>s.of||s.name+'@'+s.line;
 const saw=(key,v)=>{if(spans&&key&&!mute)spans.set(key,unite(spans.get(key),v))};
 // A value on its way into p. The checker refuses the program unless it fits, so it does from here on.
 function into(p,v,key){
  const d=decl(p);if(d.t!=='int')return v;
  const ok=(d.lo===null||v.lo!==null&&v.lo>=d.lo)&&(d.hi===null||v.hi!==null&&v.hi<=d.hi)&&(!p.nonzero||v.nz);
  mark(fits,key,ok);if(ok)return v;
  return carry(Z(d.lo===null?v.lo:v.lo===null||v.lo<d.lo?d.lo:v.lo,d.hi===null?v.hi:v.hi===null||v.hi>d.hi?d.hi:v.hi,v.nz||!!p.nonzero),v.far);
 }
 const step=(a,b,op)=>{try{return math(a,b,op,0)}catch(e){if(!e?.diagnostic)throw e;return {...Z(),errs:['DivideByZero']}}};
 // Walk the left spine explicitly so flat arithmetic stays in source order
 // without consuming several host frames per operand. Keep ?? lazy.
 function value(e,env){
  if(e.k==='binary'&&e.a.k==='binary'&&e.op!=='??'){
   const stack=[];
   while(e.k==='binary'&&e.op!=='??'){charge();stack.push(e);e=e.a}
   let v=value(e,env);
   while(stack.length){
    const x=stack.pop();
    v=observe(x,worth(x,env,v));
   }
   return v;
  }
  charge();
  return observe(e,worth(e,env));
 }
 function observe(e,v){
  if(e.within)mark(fits,e,v.lo!==null&&v.lo>=e.within.lo&&v.hi!==null&&v.hi<=e.within.hi);
  return v;
 }
 function charge(){if(++work>limits.work*8)throw new GiveUp()}
 function worth(e,env,left){
  switch(e.k){
   case 'num':return Z(e.v,e.v);
   case 'name':{const x=env.get(e.name);if(!x||x.count)throw new GiveUp();return x}
   case 'any':return Z();
   case 'prop':return value(e.a,env);
   case 'index':{
    const a=env.get(e.name),i=value(e.index,env);if(!a?.count)throw new GiveUp();
    const end=e.top?env.get(e.top):a.count;
    mark(safe,e,i.lo!==null&&i.lo>=0n&&i.hi!==null&&end.lo!==null&&i.hi<end.lo);
    return a.holds;
   }
   case 'binary':{
    if(e.op==='??')return unite(value(e.a,env),value(e.b,env));
    const a=left??value(e.a,env),b=value(e.b,env);
    if(inverse[e.op])throw new GiveUp();
    const v=e.op==='*'&&e.a.k==='name'&&e.b.k==='name'&&e.a.name===e.b.name?square(a):step(a,b,e.op);
    if(e.op==='/'||e.op==='%')mark(safe,e,!v.errs?.length);
    // Within one turn, a remainder is a difference.
    if(e.turn!==undefined&&a.lo!==null&&a.hi!==null&&a.lo>=e.turn&&a.hi<e.turn+b.lo)return Z(a.lo-e.turn,a.hi-e.turn);
    let far;
    if(e.op==='+'){far=a.far?shifted(a.far,b.lo,b.hi):new Map();if(b.far)for(const [k,x] of shifted(b.far,a.lo,a.hi))if(!far.has(k))far.set(k,x)}
    else if(e.op==='-'&&a.far)far=shifted(a.far,b.hi===null?null:-b.hi,b.lo===null?null:-b.lo);
    return carry(Z(v.lo,v.hi,v.nz),far);
   }
   case 'call':{
    if(e.name==='error')return Z();
    if(e.name==='len'){const a=env.get(e.args[0].name);if(!a?.count)throw new GiveUp();return a.count}
    if(e.name==='finite_int')return Z();
    const f=output(e.name),xs=e.args.map(a=>a.k==='part'||a.k==='name'&&env.get(a.name)?.count?null:value(a,env));
    if(!f&&(e.name==='min'||e.name==='max')){const v=step(xs[0],xs[1],e.name);return Z(v.lo,v.hi,v.nz)}
    if(!f||!f.output)return Z();
    f.params.forEach((p,i)=>{if(xs[i])into(p,xs[i],e.args[i])});
    if(f.fields)return f.outputs.map(o=>Z(o.lo,o.hi,o.nz));
    return f.type==='int'?Z(f.output.lo,f.output.hi,f.output.nz):Z();
   }
  }
  throw new GiveUp();
 }
 const square=a=>{if(a.lo===null||a.hi===null)return Z(0n);const p=a.lo*a.lo,q=a.hi*a.hi;return Z(a.lo<=0n&&a.hi>=0n?0n:p<q?p:q,p>q?p:q)};
 // The states in which e is true (or false), or null if there are none.
 function when(e,env,yes){
  if(!env)return null;
  if(e.k==='logic'){
   if((e.op==='and')===yes)return when(e.b,when(e.a,env,yes),yes);
   return join(when(e.a,env,yes),when(e.b,when(e.a,env,!yes),yes));
  }
  if(e.k!=='binary'||!inverse[e.op])throw new GiveUp();
  let a=value(e.a,env),b=value(e.b,env);const op=yes?e.op:inverse[e.op];
  const cap=(x,lo,hi)=>Z(lo===null||x.lo!==null&&x.lo>=lo?x.lo:lo,hi===null||x.hi!==null&&x.hi<=hi?x.hi:hi,x.nz),add=(x,d)=>x===null?null:x+d;
  if(op==='<'||op==='<='){const d=op==='<'?1n:0n;[a,b]=[cap(a,null,add(b.hi,-d)),cap(b,add(a.lo,d),null)]}
  else if(op==='>'||op==='>='){const d=op==='>'?1n:0n;[a,b]=[cap(a,add(b.lo,d),null),cap(b,null,add(a.hi,-d))]}
  else if(op==='=='){const c=cap(a,b.lo,b.hi);a=b=Z(c.lo,c.hi,a.nz||b.nz)}
  else{
   const drop=(x,y)=>{
    if(y.lo===null||y.lo!==y.hi)return x;
    const lo=x.lo===y.lo?x.lo+1n:x.lo,hi=x.hi===y.lo?x.hi-1n:x.hi;return Z(lo,hi,x.nz||y.lo===0n);
   };
   [a,b]=[drop(a,b),drop(b,a)];
  }
  const empty=x=>x.lo!==null&&x.hi!==null&&(x.lo>x.hi||x.nz&&x.lo===0n&&x.hi===0n);
  if(empty(a)||empty(b))return null;
  const out=new Map(env),tell=(name,v)=>{const x=out.get(name);out.set(name,{...x,...meet(x,v)})};
  const put=(e,v)=>{   // the range of e says something about a variable in it
   if(e.k==='name')tell(e.name,v);
   else if(e.k==='binary'&&e.a.k==='name'&&e.b.k==='num'&&(e.op==='+'||e.op==='-')){const d=e.op==='+'?-e.b.v:e.b.v;tell(e.a.name,Z(add(v.lo,d),add(v.hi,d)))}
   else if(e.k==='call'&&e.name==='len'){const x=out.get(e.args[0].name);out.set(e.args[0].name,{...x,count:meet(x.count,v)})}
  };
  const meet=(x,y)=>Z(x.lo===null||y.lo!==null&&y.lo>x.lo?y.lo:x.lo,x.hi===null||y.hi!==null&&y.hi<x.hi?y.hi:x.hi,x.nz||y.nz);
  put(e.a,a);put(e.b,b);return out;
 }
 const both=(x,y)=>x===y?x:x.count?{...x,count:unite(x.count,y.count),holds:unite(x.holds,y.holds),put:unite(x.put,y.put)}:{...unite(x,y),decl:x.decl,spot:x.spot};
 function join(a,b){
  if(!a||!b)return a||b;
  const out=new Map();for(const [n,x] of a)if(b.has(n)){const y=b.get(n);out.set(n,both(x,y))}
  return out;
 }
 const alike=(x,y)=>x===y||y&&(x.count?y.count&&same(x.count,y.count)&&same(x.holds,y.holds)&&(x.put===y.put||x.put&&y.put&&same(x.put,y.put)):!y.count&&same(x,y));
 const equal=(a,b)=>{if(a.size!==b.size)return false;for(const [n,x] of a)if(!alike(x,b.get(n)))return false;return true};
 /* The state without the names that a block has added. A state is only changed by the block that
    made it, before it hands it on, so one with nothing to drop is handed on as it is. */
 const only=(env,names)=>{
  if(!env)return env;
  let all=true;for(const n of env.keys())if(!names.has(n)){all=false;break}
  if(all)return env;
  const out=new Map();for(const [n,x] of env)if(names.has(n))out.set(n,x);return out;
 };
 // What a loop writes may be anything of its type.
 function loose(env,written){
  const out=new Map(env);
  for(const n of written){const x=out.get(n);if(!x)continue;
   if(x.count)out.set(n,{...x,holds:x.cells?Z(...x.cells):Z()});
   else{const d=x.decl?decl(x.decl):Z();out.set(n,{...Z(d.lo,d.hi,!!x.decl?.nonzero),decl:x.decl,spot:x.spot})}}
  return out;
 }
 /* The state at the start of any later trip. First what is written may be anything of
    its type. Then one trip from there shows how far each number moves, and the number
    of trips limits how far it gets. That limit makes the next look sharper. */
 function widen(s,now,written,k,enter){
  let any=loose(now,written);const numbers=[...written].filter(n=>now.get(n)&&!now.get(n).count),lists=[...written].filter(n=>now.get(n)?.count);
  mute++;
  try{
   for(let look=0;look<4;look++){
    const tag='t'+serial++,mark=env=>{if(!env)return env;const out=new Map(env);for(const n of numbers){const x=out.get(n);out.set(n,{...x,far:new Map(x.far||[]).set(tag+n,[0n,0n])})}for(const n of lists)out.set(n,{...out.get(n),put:null});return out};
    const start=enter(any,null);if(!start)return any;
    const inside=mark(start),after=only(block(s.body,inside),new Set(now.keys()));if(!after)return any;
    const moves=new Map(numbers.map(n=>[n,after.get(n)?.far?.get(tag+n)||[null,null]]));
    // How many trips are left, counting one more start that the test then ends?
    let left=null;const few=n=>{if(n<0n)n=0n;if(left===null||n<left)left=n};
    if(s.k==='for'&&!s.from)few(BigInt(s.count)-k);
    else if(s.k==='for'&&now.get(s.from).count.hi!==null)few(now.get(s.from).count.hi-k);
    else for(const n of numbers){   // a number that always moves on, inside the limits of the test
     const [l,h]=moves.get(n),x=now.get(n),in_=start.get(n);
     if(l!==null&&l>0n&&x.lo!==null&&in_.hi!==null)few(in_.hi<x.lo?0n:(in_.hi-x.lo)/l+1n);
     if(h!==null&&h<0n&&x.hi!==null&&in_.lo!==null)few(in_.lo>x.hi?0n:(x.hi-in_.lo)/-h+1n);
    }
    const next=new Map(any);let better=false;
    // An element is what it was before the loop, or something that a trip has put there.
    for(const n of lists){
     const x=now.get(n),a=any.get(n),put=after.get(n).put,h=unite(x.holds,put),lo=h.lo===null||a.holds.lo!==null&&a.holds.lo>h.lo?a.holds.lo:h.lo,hi=h.hi===null||a.holds.hi!==null&&a.holds.hi<h.hi?a.holds.hi:h.hi;
     if(lo!==a.holds.lo||hi!==a.holds.hi)better=true;
     next.set(n,{...a,holds:Z(lo,hi,a.holds.nz||h.nz),put:unite(x.put,put)});
    }
    for(const n of numbers){
     const [l,h]=moves.get(n),x=now.get(n),a=any.get(n),down=l===null?null:l>=0n?0n:left===null?null:l*left,up=h===null?null:h<=0n?0n:left===null?null:h*left,z=after.get(n);
     let lo=x.lo===null||down===null?null:x.lo+down,hi=x.hi===null||up===null?null:x.hi+up;
     // It is also what it was before the loop, or what the last trip has left.
     const l2=low(x.lo,z.lo),h2=high(x.hi,z.hi);if(l2!==null&&(lo===null||l2>lo))lo=l2;if(h2!==null&&(hi===null||h2<hi))hi=h2;
     if(lo===null||a.lo!==null&&a.lo>lo)lo=a.lo;if(hi===null||a.hi!==null&&a.hi<hi)hi=a.hi;
     if(lo!==a.lo||hi!==a.hi)better=true;
     next.set(n,carry({...Z(lo,hi,a.nz),decl:a.decl,spot:a.spot},x.far&&shifted(x.far,down,up)));
    }
    any=next;if(!better)return any;
   }
   return any;
  }finally{mute--}
 }
 function loop(s,env){
  if(s.parallel)throw new GiveUp();
  // A loop inside another gets a smaller share of the work, each time anew.
  const before=work,share=limits.work>>3*deep;
  deep++;try{return follow(s,env,()=>work-before>share)}finally{deep--}
 }
 function follow(s,env,tired){
  const names=new Set(env.keys()),written=writes(s.body);let out=null,now=env;
  const list=s.from&&env.get(s.from);if(s.from&&!list?.count)throw new GiveUp();
  // begin(k) is the state in which trip k starts, or null if there is no such trip.
  const enter=(state,k)=>{
   if(s.k==='for'&&s.from){
    if(k!==null&&list.count.hi!==null&&k>=list.count.hi)return null;
    return new Map(state).set(s.name,state.get(s.from).holds);
   }
   if(s.k==='for'){
    if(k!==null&&k>=BigInt(s.count)||!s.count)return null;
    return new Map(state).set(s.name,k===null?Z(s.start,s.start+BigInt(s.count)-1n):Z(s.start+k,s.start+k));
   }
   return s.k==='while'?when(s.e,state,true):state;
  };
  const leave=(state,k)=>s.k==='forever'?null:s.k==='while'?when(s.e,state,false):s.from?(k===null||list.count.lo===null||k>=list.count.lo?state:null):k===null||k>=BigInt(s.count)?state:null;
  const seen=state=>{if(state&&s.k==='for')saw(spot(s),state.get(s.name));if(state&&s.counter)saw(s.counter.of,state.get(s.counter.name))};
  for(let k=0n;;k++){
   // An independent first pass may take the already conservative
   // widening branch immediately for outer loops. No trip is omitted
   // from the proof: the abstract head covers every iteration.
   if((widenOuter&&deep===1&&!s.from)||k>=BigInt(limits.trips)||tired()){
    const any=widen(s,now,written,k,enter),start=enter(any,null);seen(start);if(start)block(s.body,start);
    return only(join(out,leave(any,null)),names);
   }
   out=join(out,leave(now,k));
   const start=enter(now,k);if(!start)return only(out,names);
   seen(start);const next=only(block(s.body,start),names);if(!next)return only(out,names);
   // The same state again: every later trip is like this one.
   if((s.k!=='for'||s.from)&&equal(next,now)){if(s.k==='for')out=join(out,next);return only(out,names)}
   now=next;
  }
 }
 // A call that changes an array: unless it only moves the elements, any value of its type may be in there now.
 function lends(e,env){
  const f=output(e.name);if(!f)throw new GiveUp();
  for(const i of e.changes){
   const x=env.get(e.args[i].name),p=f.params[i];if(!x?.count)throw new GiveUp();if(p.keeps)continue;
   const c=p.cells?.domain||x.cells,v=c?Z(...c):Z();
   saw(x.spot,v);env.set(e.args[i].name,{...x,holds:unite(x.holds,v),put:unite(x.put,v)});
  }
 }
 function block(stmts,env){
  const names=new Set(env.keys());env=new Map(env);
  for(const s of stmts){
   if(++work>limits.work*8)throw new GiveUp();if(!mute)ran.add(s);
   switch(s.k){
    case 'let':case 'var':{const v=value(s.e,env);if(!s.counts)saw(spot(s),v);env.set(s.name,{...into({...s,type:'int'},v,s),decl:s.k==='var'?{...s,type:'int'}:null,spot:s.counts?null:spot(s)});break}
    case 'set':{
     const v=value(s.e,env),x=env.get(s.name);if(!x||x.count)throw new GiveUp();
     saw(x.spot,v);env.set(s.name,{...(x.decl?into(x.decl,v,s):v),decl:x.decl,spot:x.spot});break;
    }
    case 'unpack':{const r=value(s.e,env);s.names.forEach((n,i)=>env.set(n,Array.isArray(r)?r[i]:Z()));break}
    case 'array':{const v=value(s.e,env),n=BigInt(s.exact);if(!s.blank)saw(spot(s),v);env.set(s.name,{count:Z(n,n),holds:Z(v.lo,v.hi,v.nz),cells:s.cells?.domain,spot:spot(s)});break}
    case 'put':{
     const v=value(s.e,env);value(s.at,env);const x=env.get(s.name);if(!x?.count)throw new GiveUp();
     saw(x.spot,v);env.set(s.name,{...x,holds:unite(x.holds,v),put:unite(x.put,v)});break;
    }
    case 'print':if(s.e)value(s.e,env);break;
    case 'assert':mark(holds,s,!when(s.e,env,false));env=when(s.e,env,true);if(!env)return null;break;
    case 'return':{
     if(s.e.changes)lends(s.e,env);
     if(s.e.k==='record')s.e.args.forEach((x,i)=>into(fn.fields[i],value(x,env),x));
     else if(!fn.fields){const v=value(s.e,env);if(!Array.isArray(v)&&!(s.e.k==='call'&&s.e.name==='error')){if(!(s.e.k==='call'&&s.e.name===fn.name))saw('return',v);else saw('return',Z());into(fn,v,s)}}
     else value(s.e,env);
     return null;
    }
    case 'if':{const a=when(s.e,env,true),b=when(s.e,env,false);env=join(a&&block(s.yes,a),b&&block(s.no,b));break}
    case 'match':{
     const v=value(s.e,env);let out=null;
     for(const a of s.arms){const inner=new Map(env);if(a.tag==='Ok')inner.set(a.name,Array.isArray(v)?Z():v);out=join(out,block(a.body,inner))}
     env=out;break;
    }
    case 'while':case 'for':case 'forever':env=loop(s,env);break;
    default:throw new GiveUp();
   }
   if(!env)return null;
   if(s.e?.changes)lends(s.e,env);
   if(env.size>names.size+400)throw new GiveUp();
  }
  return only(env,names);
 }
 try{
  let env=new Map();
  for(const p of fn.params){
   const d=decl(p);
   env.set(p.name,d.t==='int'?{...Z(d.lo,d.hi,d.nz)}:{count:p.exact?Z(BigInt(p.exact),BigInt(p.exact)):Z(0n,d.cap),holds:d.t.startsWith('text')?Z(0n,255n):d.cells?Z(...d.cells):Z(),cells:d.cells});
  }
  for(const s of fn.requires)env=when(s.e,env,true);
  if(env)block(body,env);
  return {fits:x=>fits.get(x)===true,safe:e=>safe.get(e)===true,holds:s=>holds.get(s)===true,idle:s=>!ran.has(s)};
 }catch(e){if(e instanceof GiveUp){spans?.clear();return null}throw e}
}
return {walk};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Walk;
