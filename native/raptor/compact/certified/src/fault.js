/* Can this program divide by zero, use an index outside an array, or put a number
   where it does not fit?

   Each / and % is a site, and so is each index, each value that goes into a range
   (over and under are two sites) and each call with a requirement. A bad site is one
   where the divisor is zero, the index is outside, or the value does not fit. For every site and for the whole function there
   are three answers, each with a proof:
     safe      no admitted input leads to a bad site
     unsafe    every admitted input does
     depends   some do and some do not, and it says which
   and unknown. The compiler accepts a function only if the answer is safe.

   The question is turned into one about halting. The function is rewritten so
   that it returns exactly when it would have come to a bad site, and runs forever
   when it would have returned. Then the halting machine (halt.js) decides it. The
   rewriting is proved in Lean for the core language, see proof/Faults.lean. */
const Faults=(()=>{
'use strict';
const num=(v,line)=>({k:'num',v:BigInt(v),line}),id=(name,line)=>({k:'name',name,line}),bin=(op,a,b,line)=>({k:'binary',op,a,b,line});
const opposite={'<':'>=','<=':'>','>':'<=','>=':'<','==':'!=','!=':'=='};
const negate=e=>e.k==='logic'?{...e,op:e.op==='and'?'or':'and',a:negate(e.a),b:negate(e.b)}:{...e,op:opposite[e.op]};
const copy=x=>structuredClone(x);
const divides=e=>e.k==='binary'&&(e.op==='/'||e.op==='%');

/* Number the sites of a function in the order in which a run meets them on one
   path. sites[n] is {n, line, k, e}. An operation that the source handles, with
   match, ? or a Result, is no site: a bad value has its own path there.
   A function that is called is safe by itself, so the call is no site either.
   fn.handled lists the handled operations as {n, line, k, e, how}. */
const limits=p=>[p.domain?.[0]??p.floor,p.domain?.[1]??p.ceiling];
function survey(fn,callee=()=>undefined){
 const sites=[],handled=fn.handled=[];
 // What a caller has to prove, as written.
 fn.demands=fn.body.filter(s=>s.k==='require'&&!s.when).map(s=>s.e);
 fn.typed=fn.params.map(p=>({domain:p.domain,nonzero:p.nonzero}));
 // e goes to a place that holds only some numbers. Each way to miss it is a site.
 const fit=(e,p,line,into)=>{
  const [lo,hi]=limits(p),list=[];
  const put=(k,limit)=>{if(e.k==='num'&&(k==='over'?e.v<=limit:k==='under'?e.v>=limit:e.v!==0n))return;const n=sites.length;sites.push({n,line,k,e,limit,into});list.push({n,k,limit})};
  if(hi!==undefined)put('over',hi);if(lo!==undefined)put('under',lo);if(p.nonzero)put('zero');
  return list.length?list:undefined;
 };
 const called=e=>{   // the types and requirements of the function that is called
  const f=e.name===fn.name?fn:callee(e.name);if(!f?.typed||f.params.length!==e.args.length||e.fits)return;
  e.fits=e.args.map((a,i)=>fit(a,f.typed[i],e.line,f.params[i]));
  if(f.demands.length){e.need={n:sites.length,k:'need',demands:f.demands,params:f.params.map(p=>p.name)};sites.push({n:e.need.n,line:e.line,k:'need',e,demands:f.demands})}
 };
 const cells=new Map();
 const own=(e,how)=>{   // e is handled: by the caller, or here
  if(e.k==='prop'){own(e.a,'caller');return}
  if(e.k==='call'&&callee(e.name)?.maybe===false)e.sound=true;
  if(e.handled!==undefined||e.grid||!(divides(e)&&!(e.b.k==='num'&&e.b.v!==0n)||e.k==='index'))return;
  e.handled=handled.length;handled.push({n:e.handled,line:e.line,k:divides(e)?'divide':'index',e,how});
 };
 const grids=new Map();
 const add=(e,k,more)=>{
  if(e.site!==undefined)return;
  // A row and a column are checked one after the other. Together they are one site.
  const old=e.grid&&grids.get(e.grid);if(old){e.site=old.n;if(e.k==='index')Object.assign(old,{e,done:e});return}
  e.site=sites.length;sites.push({n:e.site,line:e.line,k,e,...more});if(e.grid)grids.set(e.grid,sites.at(-1));
 };
 const inner=e=>{if(e.k==='binary'||e.k==='logic'||e.k==='shift'){expr(e.a);if(e.b)expr(e.b)}else if(e.k==='index')expr(e.index);else if(e.k==='call'||e.k==='record'){(e.args||[]).forEach(expr);if(e.k==='call')called(e);else if(fn.fields)e.fits=e.args.map((a,i)=>fit(a,fn.fields[i],e.line,fn.fields[i]))}else if(e.k==='prop'){own(e,'caller');inner(e.a)}};
 function expr(e){
  if(!e||typeof e!=='object')return;
  if(e.k==='binary'&&e.op==='??'){own(e.a,'here');inner(e.a);expr(e.b);return}
  inner(e);
  if(divides(e)&&!(e.b.k==='num'&&e.b.v!==0n))add(e,'divide',{op:e.op});
  else if(e.k==='index')add(e,'index');
 }
 const block=body=>body.forEach(s=>{
  if(['require','ensure','decreases','invariant'].includes(s.k))return;
  if(s.auto){const {k,e,how}=s.auto;s.auto.n=handled.length;handled.push({n:s.auto.n,line:s.line,k,e:copy(e),how,into:s.auto.into})}
  const whole=()=>{if(s.e.grid)add(s.e,'index')};   // no caller hears about a grid
  if(s.k==='match'){own(s.e,'here');inner(s.e);whole()}
  else if(s.k==='return'&&fn.maybe&&!fn.explicitErrors&&s.e){own(s.e,'caller');inner(s.e);whole()}
  else if(s.e)expr(s.e);
  if(['let','var'].includes(s.k))cells.set(s.name,s);
  const to=s.k==='return'?!fn.fields&&!(s.e.k==='call'&&s.e.name===fn.name)&&fn:['let','var'].includes(s.k)?s:s.k==='set'&&cells.get(s.name);
  if(to&&!s.quiet&&s.e&&!(s.e.k==='call'&&s.e.name==='error'))s.fit=fit(s.e,to,s.line,to);
  if(s.k==='put'){expr(s.index);add(s.at,'index',{write:true})}
  if(s.k==='assert'&&s.bounds&&!s.counted)add(s,s.code==='Empty'?'empty':s.code==='Capacity'?'full':'index',s.code==='Empty'?{}:{write:true});
  for(const b of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(b)block(b);
 });
 block(fn.body);
 // A number that wraps or is clamped is handled as well: a value outside its type goes on inside it.
 const named=new Map();
 (function each(x){
  if(Array.isArray(x)){x.forEach(each);return}if(!x||typeof x!=='object')return;
  if(['require','ensure','decreases','invariant'].includes(x.k))return;
  if(x.within){
   const {id,how,type,calm}=x.within;let n=named.get(id);
   if(n===undefined){named.set(id,n=handled.length);handled.push({n,line:x.line,k:how,e:copy(x),how,into:{as:type},calm:!!calm})}
   x.within={...x.within,n};
  }
  for(const k of Object.keys(x))if(!['keeps','decreases','auto','fit','fits','need'].includes(k))each(x[k]);
 })(fn.body);
 return sites;
}

// Nothing follows a statement that cannot continue.
const ends=s=>s?.k==='return'||s?.k==='forever'||s?.k==='if'&&ends(s.yes.at(-1))&&ends(s.no.at(-1))||s?.k==='match'&&s.arms.every(a=>ends(a.body.at(-1)));
const trim=body=>{const at=body.findIndex(ends);return at<0?body:body.slice(0,at+1)};
/* Rewrite a function so that it returns exactly when the original comes to a bad site.
   goal.open      the sites that still need an answer. The others are proved safe.
   goal.site      count only this site. Any other bad site is then an end like a return.
   goal.pass      with a site: return when the site is first reached and is not bad.
   goal.handled   count only this operation, which the source handles. All others are ends.
   goal.sure      only for the answer `unsafe`: conditions that describe a set of inputs.
                  The function is known to end. Then a call to itself either comes to a bad
                  site, and so does the run, or it returns some value. A call with arguments
                  in the same set never returns, by induction (sure_fails in Faults.lean).
   A choice that is not known is written as `any`. A proof about the result covers
   every choice, so it covers the real one. */
class Beyond extends Error{}
function aim(fn,goal){
 let serial=0,vague=false;
 const open=new Set(goal.open),extra=[];
 const spin=line=>({k:'forever',line,body:[]}),end=line=>({k:'return',line,e:num(0,line)});
 const branch=(e,yes,no,line)=>({k:'if',line,e,yes,no});
 const chance=line=>{vague=true;return bin('==',{k:'any',line},num(0,line),line)};
 const hit=(n,line)=>goal.site===undefined&&goal.handled===undefined||goal.site===n&&!goal.pass?end(line):spin(line);
 // What follows a site that was not bad.
 const past=(n,line)=>goal.pass&&goal.site===n?[end(line)]:[];
 const here=(bad,n,line)=>!open.has(n)?past(n,line):[branch(bad,[hit(n,line)],[],line),...past(n,line)];
 const outside=(e,at)=>({k:'logic',op:'or',line:e.line,a:bin('<',copy(at),num(0,e.line),e.line),b:bin('>=',copy(at),e.top?id(e.top,e.line):{k:'call',name:'len',line:e.line,args:[id(e.like||e.name,e.line)]},e.line)});
 // In a grid the row and the column were checked before.
 const within=(e,index,line)=>e.grid?past(e.site,line):here(outside(e,index),e.site,line);
 // The tests that x fits. x is then used once more, so it may need a name.
 const settled=(e,out)=>{
  if(simple(e))return e;
  const name='$fit'+serial++;out.push({k:'let',type:'int',declaration:'int',line:e.line,name,e});return id(name,e.line);
 };
 const missed={over:(e,c)=>bin('>',copy(e),num(c.limit,e.line),e.line),under:(e,c)=>bin('<',copy(e),num(c.limit,e.line),e.line),zero:e=>bin('==',copy(e),num(0,e.line),e.line)};
 const fits=(e,list,out,line)=>{
  if(!list||!list.some(c=>open.has(c.n)||goal.pass&&goal.site===c.n))return e;
  const x=settled(e,out);for(const c of list)out.push(...here(missed[c.k](x,c),c.n,line));return x;
 };
 const met=(e,args,out)=>{   // the types and requirements of the function that e calls
  args=args.map((a,i)=>fits(a,e.fits?.[i],out,e.line));const need=e.need;
  if(!need||!open.has(need.n)&&!(goal.pass&&goal.site===need.n))return args;
  args=args.map(a=>settled(a,out));const map=new Map(need.params.map((p,i)=>[p,args[i]]));
  out.push(...here(join('or',need.demands.map(d=>place(negate(d),map))),need.n,e.line));return args;
 };
 const place=(e,map)=>e.k==='name'?map.has(e.name)?copy(map.get(e.name)):{...e}:e.k==='num'?{...e}:e.k==='call'?{...e,args:e.args.map(x=>place(x,map))}:{...e,a:place(e.a,map),b:place(e.b,map)};
 const join=(op,xs)=>xs.reduce((a,b)=>({k:'logic',op,line:a.line,a,b}));
 const cases=(list,map)=>join('or',list.map(cell=>join('and',cell.map(c=>place(c,map)))));
 const same=(args,line)=>{
  if(!goal.sure.length)return [end(line)];
  if(fn.params.some((p,i)=>p.type!=='int'&&args[i].k!=='name'))return [];
  return [branch(cases([goal.sure],new Map(fn.params.map((p,i)=>[p.name,args[i]]))),[end(line)],[],line)];
 };
 /* The checks that a run makes while it computes e, in order, and e without them.
    out collects statements. A call of the function to itself is either the place
    where the run ends, or it returns some value that the function promises. */
 function lift(e,out){
  const x=raise(e,out),f=e?.within;
  if(!f||goal.handled===undefined||f.n!==goal.handled)return x;
  const y=settled(x,out),{line}=e;
  out.push(branch({k:'logic',op:'or',line,a:bin('<',copy(y),num(f.lo,line),line),b:bin('>',copy(y),num(f.hi,line),line)},[end(line)],[],line));
  return y;
 }
 function raise(e,out){
  if(!e||typeof e!=='object')return e;
  const {k,line}=e;
  if(k==='logic'){
   const a=lift(e.a,out),more=[],b=lift(e.b,more);
   if(more.length)out.push(e.op==='and'?branch(copy(a),trim(more),[],line):branch(copy(a),[],trim(more),line));
   return {...e,a,b};
  }
  if(k==='binary'){
   if(e.op==='??')throw new Beyond();
   const a=lift(e.a,out),b=lift(e.b,out);
   if(divides(e)&&e.site!==undefined)out.push(...here(bin('==',copy(b),num(0,line),line),e.site,line));
   return {...e,a,b};
  }
  if(k==='index'){
   const index=lift(e.index,out);
   if(e.site!==undefined)out.push(...within(e,index,line));
   return {...e,index};
  }
  if(k==='prop'){
   // This failure is handed to the caller, which is an end like any other.
   const x=handled(e.a,out);
   if(e.auto&&!divides(x)&&x.k!=='index'&&(x.k!=='call'||x.sound||['min','max','len','bits','sbits'].includes(x.name)))return x;   // it cannot fail
   if(!divides(x)&&x.k!=='index')throw new Beyond();
   out.push(branch(wrong(x),[spin(line)],[],line));
   return x;
  }
  if(k==='call'&&e.name===fn.name){
   const args=met(e,e.args.map(a=>lift(a,out)),out),name='$got'+serial++;
   if(fn.fields)throw new Beyond();
   if(goal.sure){vague=true;out.push(...same(args,line))}
   else out.push(branch(chance(line),[{k:'return',line,e:{...e,args:copy(args)}}],[],line));
   extra.push({k:'var',type:'int',declaration:'int',line,name,e:num(0,line)});
   out.push({k:'set',line,name,e:{k:'any',line}});
   const not=c=>out.push(branch(c,[spin(line)],[],line)),me=()=>id(name,line);
   if(fn.nonzero)not(bin('==',me(),num(0,line),line));
   const lo=fn.floor??fn.domain?.[0],hi=fn.ceiling??fn.domain?.[1];
   if(lo!==undefined)not(bin('<',me(),num(lo,line),line));
   if(hi!==undefined)not(bin('>',me(),num(hi,line),line));
   const map=new Map([['result',me()],...fn.params.map((p,i)=>[p.name,args[i]])]);
   for(const s of ensures)not(place(negate(s.e),map));
   return me();
  }
  if(k==='call'||k==='record'){
   const args=(e.args||[]).map(a=>lift(a,out));
   return {...e,args:met(e,args,out)};
  }
  return e;
 }
 // The same for an expression whose own failure the source handles.
 const wrong=x=>divides(x)?bin('==',copy(x.b),num(0,x.line),x.line):outside(x,x.index);
 const handled=(e,out)=>{
  const x=parts(e,out);
  if(goal.handled!==undefined&&e.handled===goal.handled)out.push(branch(wrong(x),[end(e.line)],[],e.line));
  return x;
 };
 const parts=(e,out)=>divides(e)?{...e,a:lift(e.a,out),b:lift(e.b,out)}:e.k==='index'&&!e.grid?{...e,index:lift(e.index,out)}:e.k==='call'&&e.name===fn.name?beyond():lift(e,out);
 const beyond=()=>{throw new Beyond()};
 const ensures=fn.body.filter(s=>s.k==='ensure'&&!s.sum&&simple(s.e));
 const block=body=>trim(body.flatMap(s=>{
  const line=s.line,out=[];
  switch(s.k){
   case 'require':return [s];
   case 'ensure':case 'decreases':return [];
   case 'return':
    if(s.e.k==='call'&&s.e.name===fn.name){const args=met(s.e,s.e.args.map(a=>lift(a,out)),out);return [...out,...goal.sure?same(args,line):[],{...s,e:{...s.e,args}}]}
    {const e=fn.maybe&&!fn.explicitErrors?handled(s.e,out):lift(s.e,out);if(s.fit)fits(e,s.fit,out,line)}
    return [...out,spin(line)];
   case 'if':{const e=lift(s.e,out);
    if(s.auto){const {auto,...rest}=s;return [...out,{...rest,e,yes:goal.handled===auto.n?[end(line)]:block(s.yes),no:block(s.no)}]}
    return [...out,{...s,e,yes:block(s.yes),no:block(s.no)}]}
   case 'while':{
    const e=lift(s.e,out),{decreases,keeps,...rest}=s;
    const again=[],e2=lift(s.e,again);
    // The test is checked again after each trip. A value that a call returned is read anew.
    if(JSON.stringify(e,big)!==JSON.stringify(e2,big))throw new Beyond();
    return [...out,{...rest,e,body:trim([...block(s.body.filter(x=>x.k!=='decreases'&&x.k!=='invariant')),...again])}];
   }
   case 'for':case 'forever':return [{...s,body:block(s.body.filter(x=>x.k!=='invariant'))}];
   case 'match':{const e=handled(s.e,out);return [...out,{...s,e,arms:s.arms.map(a=>({...a,body:block(a.body)}))}]}
   case 'assert':
    if(s.counted)return [];
    if(s.bounds&&!s.grid)return here(negate(copy(s.e)),s.site,line);
    if(s.bounds)return open.has(s.site)?[branch(negate(copy(s.e)),[hit(s.site,line)],[],line)]:[];
    lift(s.e,out);return out;   // proved for the whole function
   case 'put':{
    const e=lift(s.e,out),index=lift(s.index,out);out.push(...within(s.at,index,line));
    return [...out,{...s,e,index,at:{...s.at,index:copy(index)}}];
   }
   case 'let':case 'var':case 'set':case 'array':case 'print':{const e=s.e&&fits(lift(s.e,out),s.fit,out,line);return [...out,s.e?{...s,e}:s]}
   case 'unpack':{const e=lift(s.e,out);return [...out,{...s,e}]}
   default:throw new Beyond();
  }
 }));
 const first=fn.body.findIndex(s=>s.k!=='require'),head=fn.body.slice(0,first),rest=block(fn.body.slice(first));
 fn.body=[...head,...extra,...rest];fn.type='int';fn.maybe=fn.unit=false;fn.vague=vague;fn.strict=true;
 for(const k of ['fields','record','result','declaration','nonzero','domain','floor','ceiling','decreases','decreasesLine'])delete fn[k];
}
const big=(k,v)=>typeof v==='bigint'?String(v):v;
const simple=e=>e.k==='num'||e.k==='name'||e.k==='call'&&e.name==='len'||(e.k==='logic'||e.k==='binary'&&!divides(e)&&e.op!=='??')&&simple(e.a)&&simple(e.b);
return {survey,aim,Beyond};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Faults;
