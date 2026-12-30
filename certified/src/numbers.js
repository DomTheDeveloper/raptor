/* Numbers with a size, and what happens at the end of their range.
     fit      the value must be proved to fit. Raptor's own u8 is fit.
     unlim    there is no limit, so the value keeps going. That is an int.
     wrap     the value wraps around, as in a Rust release build. Numbers from
              Rust wrap, unless the import or the declaration says otherwise.
     clamp    the nearest value that fits, as in Rust's Saturating.
   Every operation on two wrap or clamp numbers of the same type gives that type
   again, at once and not only when it is stored. Everything else is exact.

   This pass runs right after parsing. It writes each such operation as exact
   arithmetic, such as (a + b) % 256, so the checker, the prover and the code
   generators need no idea of a wrapping number and trust nothing new here. */
const Numbers=(()=>{
'use strict';
const hows=['wrap','clamp','unlim','fit'];
const scalar=/^([ui])(8|16|32|64|128|size)$/;
// usize and isize are the 64-bit ones of the only native target.
const foundation=typeof module!=='undefined'&&module.exports?require('./foundation.js'):typeof RaptorFoundation!=='undefined'?RaptorFoundation:null;
const range=foundation?foundation.range:name=>{const [,s,w]=scalar.exec(name),n=w==='size'?64n:BigInt(w);return s==='u'?[0n,(1n<<n)-1n]:[-(1n<<n-1n),(1n<<n-1n)-1n]};
const num=(v,line)=>({k:'num',v:BigInt(v),line}),bin=(op,a,b,line)=>({k:'binary',op,a,b,line});
const same=(a,b)=>a.lo===b.lo&&a.hi===b.hi&&a.how===b.how&&a.name===b.name;
const least=xs=>xs.includes(null)?null:xs.reduce((a,b)=>a<b?a:b),most=xs=>xs.includes(null)?null:xs.reduce((a,b)=>a>b?a:b);
const inside=(r,lo,hi)=>r[0]!==null&&r[1]!==null&&r[0]>=lo&&r[1]<=hi;
const span=T=>[T.lo,T.hi];
/* e as a value of T. r is what is known about e by its types alone. The number
   inside carries within, so that later passes can ask whether it ever leaves T. The
   outside carries wraps. A remainder also carries turn: what to subtract if the
   number inside fits. */
function fit(e,T,r,within){
 const {line}=e,M=T.hi-T.lo+1n;
 if(inside(r,T.lo,T.hi))return e;
 e={...e,within};
 if(T.how==='clamp'){
  const call=(name,a,v)=>({k:'call',name,line,args:[a,num(v,line)]});
  if(r[0]===null||r[0]<T.lo)e=call('max',e,T.lo);
  if(r[1]===null||r[1]>T.hi)e=call('min',e,T.hi);
  return {...e,wraps:true};
 }
 const plus=(a,v)=>v?bin(v<0n?'-':'+',a,num(v<0n?-v:v,line),line):a;
 const rest=(a,turn)=>({...bin('%',a,num(M,line),line),turn});
 let out;
 if(r[0]===null)out=rest(plus(rest(plus(e,-T.lo),0n),M),M);   // the sign is not known
 else{const low=r[0]-T.lo,turn=low>=0n?0n:(-low+M-1n)/M*M;out=rest(plus(e,turn-T.lo),turn)}
 return {...plus(out,T.lo),wraps:true};
}
// The number inside of a wrapped one.
const core=e=>{let x=e;while(x&&!x.within)x=x.k==='call'?x.args[0]:x.a;return x||e};
const refill=(x,f)=>x.within?{...f(x),within:x.within}:x.k==='call'?{...x,args:[refill(x.args[0],f),x.args[1]]}:{...x,a:refill(x.a,f)};
// A wrapping made for an unknown value, around e.
const fill=(x,e)=>x.k==='any'?{...e,...(x.within?{within:x.within}:{})}:x.k==='call'?{...x,args:[fill(x.args[0],e),x.args[1]]}:{...x,a:fill(x.a,e)};

/* dry holds the names of the operations that were proved never to leave their
   type. They are left as they are. See tamed in engine.js. */
function lower(fns,fail,dry=new Set(),policies,compiler){
 let budget=32768;
 if(!fns.numbers)return;
 const sigs=new Map(fns.map(f=>[f.name,f]));
 fns.sized=new Set();
 for(const fn of fns)one(fn);
 function one(fn){
  let serial=0,touched=false;
  const field=(record,name)=>fns.records.get(record)?.fields.find(f=>f.name===name);
  const place=p=>({T:p.num||null,r:p.domain||[null,null],record:p.record,cells:p.cells});
  const nothing={T:null,r:[null,null]};
  const into=(e,T,r,line)=>{
   if(inside(r,T.lo,T.hi))return e;
   const policy=policies?.get(T.how);
   if(policy){
    if((budget-=policy.nodes+12)<0)fail('Budget',line,'Too many expanded policy operations.');
    touched=true;fn.customPolicy=true;
    return compiler.inline(policy,e,T,r,serial++);
   }
   touched=true;const id=fn.name+':'+serial++,within={id,lo:T.lo,hi:T.hi,how:T.how,type:T.say};fns.sized.add(id);
   return dry.has(id)?{...e,within:{...within,calm:true}}:fit(e,T,r,within);
  };
  // The type of a op b. A literal takes the type of the other side if it fits.
  const free=x=>x.free!==undefined;
  const joined=xs=>{
   const T=xs.find(x=>x.T)?.T;
   return T&&xs.every(x=>x.T?same(x.T,T):free(x)&&x.free>=T.lo&&x.free<=T.hi)?T:null;
  };
  // A conditional, min or max can combine a policy value with an
  // ordinary integer. Only a shared result type supplies bounds for ?.
  const choice=xs=>{
   const T=joined(xs);
   return {T,loose:!!T&&xs.some(x=>x.loose)};
  };
  const math=(op,a,b)=>{   // the range of a op b, and its value if both are literals
   const [la,ha]=a.r,[lb,hb]=b.r,add=(x,y)=>x===null||y===null?null:x+y,neg=x=>x===null?null:-x;
   if(op==='+')return [add(la,lb),add(ha,hb)];
   if(op==='-')return [add(la,neg(hb)),add(ha,neg(lb))];
   if([la,ha,lb,hb].includes(null)||[la,ha,lb,hb].some(x=>x.toString(2).length>4096))return op==='%'&&la!==null&&ha!==null?[least([la,0n]),most([ha,0n])]:[null,null];
   const size=(x,y)=>most([x<0n?-x:x,y<0n?-y:y]);
   if(op==='*'){const ps=[la*lb,la*hb,ha*lb,ha*hb];return [least(ps),most(ps)]}
   if(op==='/'){
    if(lb>0n||hb<0n){const qs=[la/lb,la/hb,ha/lb,ha/hb];if(la<=0n&&ha>=0n)qs.push(0n);return [least(qs),most(qs)]}
    const m=size(la,ha);return la>=0n&&lb>=0n?[0n,ha]:[-m,m];
   }
   if(la===ha&&lb===hb&&lb!==0n)return [la%lb,la%lb];
   const m=most([size(lb,hb)-1n,0n]);return [la>=0n?0n:most([la,-m]),ha<=0n?0n:least([ha,m])];
  };
  /* e with its operations written out, its type T and its range r. In exact mode,
     which is what ? and match ask for, nothing wraps on the way. */
  function go(e,env,exact=false){
   const {k,line}=e;
   const settle=(x,T,r)=>{
    if(!T)return {e:x,T:null,r};
    if(inside(r,T.lo,T.hi))return {e:x,T,r};
    return exact?{e:x,T,r,loose:true}:{e:into(x,T,r,line),T,r:span(T)};
   };
   switch(k){
    case 'num':return e.num?{e,T:e.num,r:[e.v,e.v]}:{e,T:null,r:[e.v,e.v],free:e.v};
    case 'name':{
     const [name,...path]=e.name.split('.');let p=env.get(name)||nothing;
     for(const f of path)p=p.record&&field(p.record,f)?place(field(p.record,f)):nothing;
     return {e,...p};
    }
    case 'field':{
     const a=go(e.a,env),f=a.record&&field(a.record,e.name);
     return {e:{...e,a:a.e},...(f?place(f):nothing)};
    }
    case 'binary':{
     const a=go(e.a,env,exact===true),b=go(e.b,env,exact===true);
     if(!['+','-','*','/','%'].includes(e.op))return {e:{...e,a:a.e,b:b.e},...nothing};
     const x={...e,a:a.e,b:b.e},r=math(e.op,a,b);
     if(free(a)&&free(b)&&r[0]!==null&&r[0]===r[1]&&!('/%'.includes(e.op)&&!b.free))return {e:x,T:null,r,free:r[0]};
     return settle(x,joined([a,b]),r);
    }
    case 'power':{
     const a=go(e.a,env,exact===true);
     let r=[1n,1n];for(let i=0;i<e.n&&r[0]!==null;i++)r=math('*',{r},a);
     if(e.n===2&&r[0]!==null&&r[0]<0n)r=[0n,r[1]];
     if(free(a)&&r[0]!==null)return {e:{...e,a:a.e},T:null,r,free:a.free**BigInt(e.n)};
     if(a.T?.how==='wrap'&&e.n>2&&!exact&&!inside(r,a.T.lo,a.T.hi)&&a.T.lo<=1n&&a.T.hi>=1n){
      // Wrap after every step, so that the numbers stay small.
      const steps=[];let p=a.r;
      for(let i=1;i<e.n;i++){p=math('*',{r:p},a);const now=p;steps.push(x=>into(x,a.T,now,line));if(!inside(p,a.T.lo,a.T.hi))p=span(a.T)}
      const ids=steps.map(f=>f({k:'any',line}));
      return {e:{...e,a:a.e,steps:ids},T:a.T,r:p};
     }
     return settle({...e,a:a.e},a.T,r);
    }
    case 'shift':{
     const a=go(e.a,env,exact===true),d=1n<<BigInt(e.n),r=a.r.map(x=>x===null?null:e.op==='<<'?x*d:x>>BigInt(e.n));
     // Without a sign, a shift and a mask are one division.
     const x=e.op==='>>'&&a.r[0]!==null&&a.r[0]>=0n?bin('/',a.e,num(d,line),line):{...e,a:a.e};
     return free(a)?{e:x,T:null,r,free:r[0]}:settle(x,a.T,r);
    }
    case 'mask':{
     const a=go(e.a,env,exact===true),r=[0n,e.m-1n];
     if(free(a)){
      const v=a.free&(e.m-1n);
      return {e:{...e,a:a.e},T:null,r:[v,v],free:v};
     }
     return {e:a.r[0]!==null&&a.r[0]>=0n?bin('%',a.e,num(e.m,line),line):{...e,a:a.e},T:a.T&&a.T.lo<=0n&&e.m-1n<=a.T.hi?a.T:null,r};
    }
    case 'ternary':{
     const c=go(e.c,env),a=go(e.a,env,exact),b=go(e.b,env,exact);
     return {e:{...e,c:c.e,a:a.e,b:b.e},...choice([a,b]),r:[least([a.r[0],b.r[0]]),most([a.r[1],b.r[1]])]};
    }
    case 'index':{
     const x={...e,index:go(e.index,env).e};if(e.more)x.more=go(e.more,env).e;
     const p=env.get(e.name);return {e:x,...(p?.cells?place(p.cells):nothing),record:p?.record};
    }
    case 'pick':{
     const f=sigs.get(e.a.name),cells=f?.gives?.cells||f?.cells,x={...e,a:go(e.a,env).e,index:go(e.index,env).e};if(e.more)x.more=go(e.more,env).e;
     return {e:x,...(cells?place(cells):nothing)};
    }
    case 'cast':{
     touched=true;const a=go(e.a,env);
     if(!e.domain)return {e:a.e,T:null,r:a.r};   // int(x) is x as an ordinary Raptor number
     if(e.num)return {e:inside(a.r,...e.domain)?a.e:into(a.e,e.num,a.r,line),T:e.num,r:inside(a.r,...e.domain)?a.r:e.domain};
     return {e:inside(a.r,...e.domain)?a.e:{k:'fit',a:a.e,domain:e.domain,declaration:e.declaration,line},T:null,r:e.domain};
    }
    case 'prop':{
     const how=e.a.k==='cast'&&e.a.domain?e.a:null,a=go(how?how.a:e.a,env,true);
     const goal=how?{domain:how.domain,declaration:how.declaration,num:how.num}:a.loose?{domain:span(a.T),declaration:a.T.say,num:a.T}:null;
     if(how)touched=true;
     if(!goal)return {e:{...e,a:a.e},T:a.T,r:a.r};
     touched=true;return {e:{...e,a:a.e,fit:goal},T:goal.num||null,r:goal.domain};
    }
    case 'do':{const inner=new Map(env),body=block(e.body,inner,true),x=e.kind==='array'?{e:e.e,...nothing,cells:inner.get(e.e.name)?.cells}:go(e.e,inner,exact);return {...x,e:{...e,body,e:x.e}}}
    case 'items':return {e:{...e,items:e.items.map(x=>go(x,env).e)},...nothing};
    case 'logic':return {e:{...e,a:go(e.a,env).e,b:go(e.b,env).e},...nothing};
    case 'not':return {e:{...e,a:go(e.a,env).e},...nothing};
    case 'call':return called(e,env,exact);
   }
   return {e,...nothing};
  }
  function called(e,env,exact){
   const {name,line}=e,f=sigs.get(name),record=!f&&fns.records.get(name);
   if(f||record){
    const to=(i)=>f?f.params[i]:e.names?.[i]?record.fields.find(x=>x.name===e.names[i]):record.fields[i];
    const x={...e,args:e.args.map((a,i)=>{const p=to(i);return p?put(a,p,env):go(a,env).e})};
    return {e:x,...(f?place(f):{...nothing,record:name})};
   }
   if(name==='error')return {e,...nothing};
   if(name==='pop'&&e.args[0]?.k==='name'&&env.get(e.args[0].name)?.cells)return {e,...place(env.get(e.args[0].name).cells)};
   const xs=e.args.map(a=>go(a,env,exact===true&&['min','max','abs'].includes(name))),x={...e,args:xs.map(a=>a.e)};
   // A decoded object has the declared policies of its fields. Keep this
   // information for both a projection and an inferred local variable.
   if(name==='from_bits'&&e.args.length===2&&fns.records.has(e.objectType))
    return {e:x,...nothing,record:e.objectType};
   if((name==='min'||name==='max')&&xs.length>1){
    const pick=name==='min'?least:most,one=name==='min'?1:0,ends=[xs.map(a=>a.r[0]),xs.map(a=>a.r[1])],r=[pick(ends[0]),pick(ends[1])];
    // One known limit is enough for that side.
    const some=ends[one].filter(v=>v!==null);if(some.length)r[one]=pick(some);
    return {e:x,...choice(xs),r,...(xs.every(free)?{free:r[0]}:{})};
   }
   if(name==='abs'&&xs.length===1){
    const [l,h]=xs[0].r,r=l===null||h===null?[0n,null]:l>=0n?[l,h]:h<=0n?[-h,-l]:[0n,most([-l,h])],T=xs[0].T;
    if(!T)return {e:x,T:null,r,...(free(xs[0])?{free:r[0]}:{})};
    if(inside(r,T.lo,T.hi))return {e:x,T,r};
    return exact?{e:x,T,r,loose:true}:{e:into(x,T,r,line),T,r:span(T)};
   }
   return {e:x,...nothing};
  }
  // e on its way into p. Where the source asks with ?, the check of p is the one that counts.
  function put(e,p,env,own=false){
   if(e.k==='items')return {...e,items:e.items.map(x=>put(x,p.cells||{},env))};
   const x=go(e,env);
   if(own&&e.k==='prop'&&p.domain&&!(e.a.k==='cast'&&x.e.fit&&!(x.e.fit.domain[0]===p.domain[0]&&x.e.fit.domain[1]===p.domain[1]))){const {fit,...rest}=x.e;return rest}
   return p.num?into(x.e,p.num,x.r,e.line):x.e;
  }
  const declared=p=>({...p,type:'int',domain:span(p.T),declaration:p.T.say,num:p.T});
  function block(body,outer,same){
   const env=same?outer:new Map(outer),deep=(b,name,p)=>{const e=new Map(env);if(name)e.set(name,p);return block(b,e)};
   const target=(name,path)=>{   // what a name or a field of it holds
    let p=env.get(name);for(const f of path||[])p=p?.record&&field(p.record,f)?{...place(field(p.record,f)),own:field(p.record,f)}:null;
    return p?.own||{};
   };
   return body.map(s=>{
    const {k}=s,t={...s};
    if(s.keeps)t.keeps=s.keeps.map(c=>({...c,e:go(c.e,env).e}));
    if(s.decreases)t.decreases=s.decreases.map(e=>go(e,env,true).e);
    if(k==='let'||k==='var'){
     if(s.type&&!s.record||s.minimum){t.e=put(s.e,s,env,true);env.set(s.name,{...place(s),own:s});return t}
     const x=go(s.e,env);t.e=x.e;
     if(!s.type&&x.T){   // the type comes from the value
      const p=declared({T:x.T});Object.assign(t,{type:p.type,domain:p.domain,declaration:p.declaration,num:p.num});touched=true;
      if(s.e.k==='prop'){const {fit,...rest}=x.e;t.e=rest}
      env.set(s.name,{T:x.T,r:span(x.T),own:p});return t;
     }
     env.set(s.name,{T:null,r:k==='let'&&!s.type?x.r:[null,null],record:s.record||x.record,cells:x.cells,own:x.cells?{...s,cells:x.cells}:s});return t;
    }
    if(k==='array'){t.e=s.e.k==='items'?put(s.e,s,env):put(s.e,s.cells||{},env);env.set(s.name,{...nothing,record:s.record,cells:s.cells,own:{cells:s.cells}});return t}
    if(k==='set'){t.e=put(s.e,target(s.name,s.path),env,!s.path);return t}
    if(k==='put'){
     t.at=go(s.at,env).e;t.index=t.at.index;if(s.more)t.more=t.at.more;
     const p=env.get(s.name);t.e=put(s.e,s.path&&p?.record?s.path.reduce((q,f)=>field(q.record,f)||{},{record:p.record}):p?.cells||{},env);return t;
    }
    if(k==='assign'){
     t.to=s.to.map(x=>x.index?go(x,env).e:x);
     t.es=s.es.map((e,i)=>s.to[i].index?put(e,env.get(s.to[i].name)?.cells||{},env):put(e,target(s.to[i].name),env));return t;
    }
    if(k==='return'){
     if(!s.e||s.implicit||s.e.k==='call'&&s.e.name==='error')return t;
     t.e=fn.result||fn.record?go(s.e,env).e:put(s.e,fn,env,!!fn.maybe);
     // Only a declared Result permits implicit propagation through a conversion.
     if(fn.maybe&&!fn.explicitErrors){
      const propagate=x=>({k:'prop',a:x,line:s.line,auto:{}});
      if(t.e.wraps)t.e=refill(t.e,propagate);
      else if(t.e.policyBinding)t.e.body[0].e=propagate(t.e.body[0].e);
     }
     return t;
    }
    if(k==='for'){
     const own=s.from&&env.get(s.from)?.cells;let p={...(own?place(own):nothing),record:s.from&&env.get(s.from)?.record};
     if(s.range){
      const ends=s.range.slice(0,2).map(e=>go(e,env));t.range=[...ends.map(x=>x.e),s.range[2]];
      const T=joined(ends);if(T)p={T,r:span(T)};   // i counts in the type of its ends, as in Rust
     }else if(!s.from){p={T:null,r:[s.start,s.start+BigInt(Math.max(0,s.count-1))]}}
     if(s.at)env.delete(s.at);
     t.body=deep(s.body,s.name,p);return t;
    }
    if(k==='match'){
     // An arm for Overflow or Underflow, or a type in ok, asks for the exact value.
     const how=s.e.k==='cast'&&s.e.domain?s.e:null,typed=s.arms.find(a=>a.tag==='Ok'&&a.domain),asks=!!typed||s.arms.some(a=>a.tag==='Overflow'||a.tag==='Underflow');
     // An error of the operation, such as a zero divisor, is matched first. A good value then wraps.
     const x=how&&asks?{...go(how.a,env,true),T:how.num||null,goal:how}:go(s.e,env,asks||'top');t.e=x.e;
     const goal=asks?x.goal||(x.loose?{domain:span(x.T),declaration:x.T.say,num:x.T}:null):null;
     t.arms=s.arms.map(a=>{
      if(a.tag!=='Ok')return {...a,body:deep(a.body)};
      if(!asks&&x.loose){
       const {lo,hi,say}=x.T,name='$raw'+serial++,p={T:x.T,r:[lo,hi],own:a};
       return {...a,name,body:[{k:'let',line:a.line,name:a.name,type:'int',domain:[lo,hi],declaration:say,num:x.T,e:into({k:'name',name,as:show(x.e),line:a.line},x.T,x.r,s.line)},...deep(a.body,a.name,p)]};
      }
      const b=!a.domain&&goal?{...a,type:'int',domain:goal.domain,declaration:goal.declaration,num:goal.num}:a;if(b!==a)touched=true;
      return {...b,body:deep(a.body,a.name,b.domain?place(b):{T:x.T,r:x.T?span(x.T):[null,null],record:x.record})};
     });
     return t;
    }
    if(k==='vec'){
     if(s.whole){const x=go(s.whole,env);t.whole=x.e;const c=s.cells||x.cells;env.set(s.name,{...nothing,cells:c,own:{cells:c}});return t}
     // [... for ...] holds what its elements are.
     const to=env.get(s.name);if(s.op==='append'&&to?.open){const x=go(s.e,env);t.e=x.e;to.open=false;if(x.T){const {type,...c}=declared({T:x.T});to.cells=to.open_.cells=c;to.own={cells:c};touched=true}return t}
     const c=['list','snapshot','slice'].includes(s.op)?s.cells||s.from&&env.get(s.from)?.cells:env.get(s.name)?.cells;
     if(s.e)t.e=['open','via','size'].includes(s.op)?go(s.e,env).e:put(s.e,c||{},env);if(s.index)t.index=go(s.index,env).e;if(s.items)t.items=s.items.map(e=>put(e,c||{},env));
     if(s.lo)t.lo=go(s.lo,env).e;if(s.hi)t.hi=go(s.hi,env).e;
     if(['list','snapshot','slice'].includes(s.op))env.set(s.name,{...nothing,cells:c,own:{cells:c},...(s.open&&!c?{open:true,open_:t}:{})});return t;
    }
    if(k==='ensure'&&s.sum)return t;
    if(k==='ensure'){const e=new Map(env);e.set('result',place(fn));t.e=go(s.e,e).e;return t}
    if(s.e)t.e=go(s.e,env).e;
    if(s.index&&typeof s.index==='object')t.index=go(s.index,env).e;
    if(s.items)t.items=s.items.map(e=>go(e,env).e);
    if(k==='cases')t.arms=s.arms.map(a=>({...a,body:deep(a.body)}));
    for(const b of ['body','yes','no'])if(s[b])t[b]=deep(s[b]);
    return t;
   });
  }
  const env=new Map(fn.params.map(p=>[p.name,{...(p.type==='int'||p.record||p.cells?place(p):nothing),own:p}]));
  fn.body=block(fn.body,env);
  if(fn.decreases)fn.decreases=fn.decreases.map(e=>go(e,env,true).e);
  if(touched)fn.sugar=true;
 }
}
// An expression as the source has it, or close to it.
const show=e=>e.wraps?show(core(e)):e.say?e.say:e.k==='prop'&&e.auto?show(e.a):e.k==='num'?String(e.v):e.k==='name'?e.as||e.name:e.k==='index'?e.name+'['+show(e.index)+']':e.k==='call'?e.name+'('+e.args.map(show).join(', ')+')':
 e.k==='binary'?[e.a,e.b].map(x=>x.wraps?core(x):x).map((x,i)=>x.k==='binary'&&(i||'*/%'.includes(e.op))?'('+show(x)+')':show(x)).join(' '+e.op+' '):'...';
return {show,hows,scalar,range,core,fill,lower};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Numbers;
