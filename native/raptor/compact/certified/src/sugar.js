/* Everyday forms such as break, bool and range(n) become the few forms that the
   checker and the code generators already know. This runs right after parsing,
   and only for a program that uses one of them. Nothing here is trusted to be
   safe: the result is checked like any program written that way by hand. */
const Sugar=(()=>{
'use strict';
const Num=typeof module!=='undefined'&&module.exports?require('./numbers.js'):Numbers;
const quiet=new Set(['len','min','max','bits','sbits']);
// Visit children in own-key order. Scalar fields have no children.
// Keep the callback before child discovery because a pass may edit a node.
function each(x,f){
 if(x===null||typeof x!=='object')return;
 if(Array.isArray(x)){for(let i=0,n=x.length;i<n;i++)each(x[i],f);return}
 f(x);
 for(const key of Object.keys(x)){
  const child=x[key];
  if(child!==null&&typeof child==='object')each(child,f);
 }
}
function some(x,f){
 if(x===null||typeof x!=='object')return false;
 if(Array.isArray(x)){
  for(let i=0,n=x.length;i<n;i++)if(some(x[i],f))return true;
  return false;
 }
 if(f(x))return true;
 for(const key of Object.keys(x)){
  const child=x[key];
  if(child!==null&&typeof child==='object'&&some(child,f))return true;
 }
 return false;
}
const size=x=>{let n=0;each(x,()=>n++);return n};
const acts=e=>some(e,x=>x.k==='prop'||x.k==='call'&&!quiet.has(x.name));
const num=(v,line)=>({k:'num',v:BigInt(v),line}),id=(name,line)=>({k:'name',name,line}),bin=(op,a,b,line)=>({k:'binary',op,a,b,line});
const ands=e=>e.k==='logic'&&e.op==='and'?[...ands(e.a),...ands(e.b)]:[e];
const fieldOf=(records,record,name)=>records.get(record)?.fields.find(f=>f.name===name);
const constructorField=(records,e,i)=>e.names?.[i]?fieldOf(records,e.name,e.names[i]):records.get(e.name)?.fields[i];
const blocks=s=>[s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].filter(Boolean);
// Resolve first assignments in lexical scope before any inlining or rewriting.
// Type evidence says which existing surface declaration to use. It never grants
// a narrower range, a nonzero divisor or an unchecked termination assumption.
function infer(fns,initial,constants,records,capacity,fail){
 const functions=new Map(fns.map(f=>[f.name,f]));
 const missing=new Map(),results=new Map(),projections=[],indexed=[];
 const slot=(name,line)=>({name,line,fields:new Set()});
 const root=x=>x?.parent?(x.parent=root(x.parent)):x;
 const kind=p=>p.gives||p.result||p.type?.includes('[')?(p.gives?.cells||p.cells)?.bool?'bool[]':'int[]':p.bool?'bool':p.record||p.type;
 function link(a,b){
  a=root(a);b=root(b);
  if(!a||!b||a===b||typeof a==='string'&&typeof b==='string')return;
  if(typeof a==='string')[a,b]=[b,a];
  if(typeof b!=='string'){
   b.parent=a;
   for(const field of b.fields)a.fields.add(field);
   a.sequence||=b.sequence;
   b=b.type;
  }
  if(!b)return;
  if(a.type&&a.type!==b)fail('TypeMismatch',a.line,'Conflicting types for '+a.name+' ('+a.type+' and '+b+'). Give it an explicit type.');
  a.type=b;
 }
 for(const f of fns){
  for(const p of f.params)if(!p.type)missing.set(p,slot(p.name,f.line));
  if(f.unit&&f.modifier!=='nohalt'&&some(f.body,s=>s.k==='return'&&!s.bare)){
   f.unit=false;results.set(f,slot('the result of '+f.name,f.line));
   // Only an explicit error exit opts an unannotated function into Result.
   // A potentially unsafe operation alone must still fail compilation.
   if(some(f.body,s=>s.k==='return'&&s.e?.k==='call'&&s.e.name==='error')){
    f.maybe=true;f.explicitErrors=true;
   }
  }
 }
 const solving=missing.size||results.size;
 const param=p=>missing.get(p)||kind(p);
 for(const f of fns){
  const args=new Map(f.params.map(p=>[p.name,param(p)]));
  const elements=new Map(f.params.filter(p=>p.record&&p.type.includes('[')).map(p=>[p.name,p.record]));
  function walk(body,env,arrays){
   // Indexing selects the element type, never the array's machine representation.
   // A caller may supply the evidence for an unannotated parameter later.
   const element=(type,e)=>{
    const owner=root(type);
    if(owner&&typeof owner==='object'){
     const projected=slot('an element',e.line);
     indexed.push({owner,projected});
     return projected;
    }
    if(owner==='bool[]')return 'bool';
   };
   const value=e=>{
    if(e?.k==='name')return env.get(e.name);
    if(e?.k==='items')return value(e.items[0])==='bool'?'bool[]':'int[]';
    if(e?.k==='call'){
     if(records.has(e.name))return e.name;
     const g=functions.get(e.name);
     if(g)return results.get(g)||kind(g);
     if(e.name==='pop')return element(value(e.args[0]),e);
     if(e.name==='from_bits')return e.objectType;
    }
    if(e?.k==='index')return arrays.get(e.name)||element(env.get(e.name),e);
    if(e?.k==='pick')return element(value(e.a),e);
    if(e?.k==='field'){
     const owner=root(value(e.a));
     if(owner&&typeof owner==='object'){
      const projected=slot(e.name,e.line);
      projections.push({owner,projected});
      return projected;
     }
     const field=fieldOf(records,owner,e.name);
     if(field?.bool||field?.record)return kind(field);
    }
    if(e?.k==='ternary')return value(e.a)||value(e.b);
    if(e?.k==='do')return e.kind==='array'?'int[]':e.kind;
    if(e?.k==='binary')return ['==','!=','<','<=','>','>='].includes(e.op)?'bool':'int';
    if(['truth','logic','not'].includes(e?.k))return 'bool';
    if(e?.k==='num')return 'int';
   };
   const sequence=name=>{const a=root(env.get(name));if(a&&typeof a==='object')a.sequence=true};
   const field=(name,key)=>root(env.get(name))?.fields?.add(key);
   function inspect(x){
    if(x.k==='index'||x.k==='put'||x.k==='vec')sequence(x.name);
    if(x.k==='field'&&x.a.k==='name')field(x.a.name,x.name);
    if(x.k==='for')sequence(x.from);
    if(x.k==='vec'&&x.op==='slice')sequence(x.from);
    if(x.k==='not'||x.k==='logic')link(value(x.a),'bool');
    if(x.k==='logic')link(value(x.b),'bool');
    if(x.k==='ternary')link(value(x.c),'bool');
    if(x.k!=='call')return;
    if(['len','sum','pop'].includes(x.name)&&x.args[0]?.k==='name')sequence(x.args[0].name);
    const g=functions.get(x.name);
    if(g)x.args.forEach((arg,i)=>{
     const p=x.names?.[i]?g.params.find(p=>p.name===x.names[i]):g.params[i];
     if(p)link(param(p),value(arg));
    });
    else if(records.has(x.name))x.args.forEach((arg,i)=>{
     if(constructorField(records,x,i)?.bool)link(value(arg),'bool');
    });
   }
   for(const s of body){
    if(initial.has(s)&&!env.has(s.name)&&!constants.has(s.name)){s.k='var';f.sugar=true}
    if(solving){
     for(const key of Object.keys(s))if(!['body','yes','no','arms'].includes(key))each(s[key],inspect);
     inspect(s);
     if(['if','while','assert','require','ensure'].includes(s.k))link(value(s.e),'bool');
     if(s.k==='set'&&s.path)field(s.name,s.path[0]);
     if(s.k==='return'&&!s.bare)link(results.get(f),value(s.e));
    }
    if(s.k==='array'&&s.record)arrays.set(s.name,s.record);
    if(['let','var','array','cell','ref'].includes(s.k)||s.k==='vec'&&['list','snapshot','slice'].includes(s.op))
     env.set(s.name,s.k==='array'||s.k==='vec'?s.cells?.bool?'bool[]':'int[]':s.type?kind(s):value(s.e));
    if(s.k==='assign'){
     // Read every right-hand side in the old scope, including during swaps.
     const values=s.es.map(value);
     s.to.forEach((t,i)=>{
      if(!t.index&&!env.has(t.name)&&!constants.has(t.name)){
       t.introduces=true;env.set(t.name,values[i]);
      }
     });
    }
    if(s.body){
     const child=new Map(env);
     if(s.k==='for'){child.set(s.name,arrays.get(s.from)||element(env.get(s.from),s)||'int');if(s.at)child.set(s.at,'int')}
     walk(s.body,child,new Map(arrays));
    }
    if(s.yes)walk(s.yes,new Map(env),new Map(arrays));
    if(s.no)walk(s.no,new Map(env),new Map(arrays));
    for(const arm of s.arms||[]){
     const child=new Map(env);if(arm.name)child.set(arm.name,kind(arm));
     walk(arm.body,child,new Map(arrays));
    }
   }
  }
  walk(f.body,args,elements);
 }
 function resolve(x){
  const a=root(x);
  if(a.fields.size){
   const choices=[...records].filter(([n,r])=>(!a.type||a.type===n)&&[...a.fields].every(k=>r.fields.some(y=>y.name===k)));
   if(choices.length!==1)fail('TypeMismatch',x.line,'Give '+x.name+' an explicit record type. Its fields do not identify a unique record.');
   a.type=choices[0][0];
  }
  const type=a.type||(a.sequence?'int[]':'int');
  if(a.sequence&&type!=='int[]'&&type!=='bool[]'&&type!=='text')fail('TypeMismatch',x.line,x.name+' needs a collection. Give it an explicit type.');
  if(type==='bool')return {type:'int',bool:true,domain:[0n,1n],declaration:'bool'};
  if(type==='int[]')return {type:'int['+capacity+']',inferred:true,declaration:type};
  if(type==='bool[]')return {type:'int['+capacity+']',cells:{bool:true,domain:[0n,1n],declaration:'bool'},inferred:true,declaration:type};
  return {type,declaration:type,...(records.has(type)?{record:type}:{})};
 }
 // A later call can identify an array's elements or the record of an unannotated parameter.
 for(const {owner,projected} of indexed)if(root(owner).type==='bool[]')link(projected,'bool');
 for(const {owner,projected} of projections){
  const field=fieldOf(records,resolve(owner).record,projected.name);
  if(field?.bool||field?.record)link(projected,kind(field));
 }
 for(const f of fns){
  for(const p of f.params)if(missing.has(p)){
   Object.assign(p,resolve(missing.get(p)));if(p.inferred||p.bool)f.sugar=true;
  }
  if(results.has(f)){
   const t=resolve(results.get(f));
   if(t.type==='text')fail('TypeMismatch',f.line,'Give '+f.name+' an explicit return type for text.');
   if(t.inferred){
    delete t.inferred;t.type='int';t.gives={n:capacity,exact:false,...(t.cells?{cells:t.cells}:{})};delete t.cells;
   }
   if(t.bool||t.gives)f.sugar=true;
   Object.assign(f,t);Object.assign(f.returns,t);
  }
 }
}

// Can this block be left at its end?
const leaves=body=>{
 const s=body.at(-1);
 return !!s&&(['return','break','continue','forever'].includes(s.k)&&!(s.k==='forever'&&jumps(s.body,'break'))||s.k==='if'&&leaves(s.yes)&&leaves(s.no)||['match','cases'].includes(s.k)&&s.arms.length>0&&s.arms.every(a=>leaves(a.body)));
};
const loops=new Set(['for','while','forever']);
// Does a break or continue here belong to the loop around this block?
const jumps=(body,kind)=>body.some(s=>kind?s.k===kind:s.k==='break'||s.k==='continue')||body.some(s=>!loops.has(s.k)&&blocks(s).some(b=>jumps(b,kind)));
const declares=(body,out=new Set())=>{each(body,x=>{if(['let','var','array','cell','ref'].includes(x.k)||x.k==='vec'&&['list','snapshot','slice'].includes(x.op)||x.k==='for'||x.tag==='Ok')out.add(x.name);if(x.k==='for'&&x.at)out.add(x.at)});return out};
const writes=(body,out=new Set())=>{each(body,x=>{if(x.k==='set'||x.k==='put')out.add(x.name);if(x.k==='assign')x.to.forEach(t=>out.add(t.name))});return out};
function rename(x,map){
 each(x,o=>{
  if(typeof o.name==='string'&&map.has(o.name)&&o.k!=='call'&&o.k!=='field')o.name=map.get(o.name);
  for(const k of ['from','at'])if(typeof o[k]==='string'&&map.has(o[k]))o[k]=map.get(o[k]);
 });
 return x;
}
/* Callees first. The last function stays the entry. Functions that call each
   other are separated by putting the body of one in place of its calls, which
   needs those calls to be the last action. */
function order(fns,fail){
 if(fns.length<2)return fns;
 const by=new Map(fns.map(f=>[f.name,f])),main=fns.at(-1);
 if(by.size<fns.length)return fns;
 const uses=f=>{const out=new Map();each(f.body,x=>{if(x.k==='call'&&by.has(x.name)&&x.name!==f.name&&!out.has(x.name))out.set(x.name,x.line)});return out};
 const at=new Map(fns.map((f,i)=>[f.name,i]));
 if(fns.every(f=>[...uses(f).keys()].every(n=>at.get(n)<at.get(f.name))))return fns;
 const original=new Map(fns.map(f=>[f.name,structuredClone(f.body)]));
 const out=[],done=new Set(),stack=[];let serial=0;
 function visit(f){
  if(done.has(f.name))return;
  stack.push(f);
  for(let again=true,rounds=0;again;){
   again=false;
   for(const [name,line] of uses(f)){
    const g=by.get(name);if(done.has(name))continue;
    if(!stack.includes(g)){visit(g);again=true;break}
    // A cycle. Replace the calls to g inside f by the body of g.
    if(++rounds>8)fail('Recursion',line,'These functions call each other in too many ways. Merge '+f.name+' and '+name+'.');
    inline(f,g,line);again=true;break;
   }
  }
  stack.pop();done.add(f.name);out.push(f);
 }
 function inline(f,g,line){
  const body=original.get(g.name),plain=[f,g].every(x=>!x.maybe&&!x.record&&!x.result);
  if(!plain)fail('Recursion',line,'Functions that call each other return integers. Merge '+f.name+' and '+g.name+'.');
  if(some(body,x=>x.k==='call'&&x.name===g.name))fail('Recursion',line,g.name+' also calls itself. Merge '+f.name+' and '+g.name+' into one function.');
  (f.partners??=[]).push({name:g.name,line});
  const go=list=>list.flatMap(s=>{
   for(const b of blocks(s)){const n=go(b);b.length=0;b.push(...n)}
   if(s.k!=='return'||s.e?.k!=='call'||s.e.name!==g.name){
    if(some(s.e,x=>x.k==='call'&&x.name===g.name)||some(s.index,x=>x.k==='call'&&x.name===g.name))fail('Recursion',s.line,f.name+' and '+g.name+' call each other. Then each call to the other must be a return of its own, such as return '+g.name+'(n - 1).');
    return [s];
   }
   if(s.e.args.length!==g.params.length)fail('Arity',s.line,'Expected '+g.params.length+' arguments.');
   const n=++serial,map=new Map([...g.params.map(p=>p.name),...declares(body)].map(x=>[x,x+'_'+g.name+n]));
   // An array goes by its name. It is the same one on both sides, with the same type.
   g.params.forEach((p,i)=>{
    if(p.type==='int')return;const e=s.e.args[i],q=e.k==='name'&&f.params.find(q=>q.name===e.name);
    if(!q||q.declaration!==p.declaration||q.type!==p.type)fail('Recursion',s.line,f.name+' and '+g.name+' call each other. Then '+f.name+' passes on an array that it was given, and '+p.name+' has the same type in both.');
    if(g.params.some((r,j)=>j<i&&r.type!=='int'&&s.e.args[j].name===e.name))fail('Shared',s.line,'This gives '+e.name+' to '+g.name+' twice. Functions that call each other need two arrays here.');
    map.set(p.name,e.name);
   });
   const copy=rename(structuredClone(body),map);
   const head=g.params.flatMap((p,i)=>p.type!=='int'?[]:({...p,k:'let',line:s.line,name:map.get(p.name),original:p.original||p.name,e:s.e.args[i]}));
   return [...head,...copy.filter(x=>x.k!=='ensure'&&!x.when).map(x=>x.k==='require'?{...x,k:'assert',line:s.line,callee:g.name}:x)];
  });
  f.body=go(f.body);f.sugar=true;
  if(size(f.body)>6000)fail('Budget',line,'These functions call each other in too many places.');
 }
 [main,...fns].forEach(visit);
 for(const f of out)if(f!==main)for(const [name,line] of uses(f))if(name===main.name)fail('Name',line,name+' is the last function, so it is the entry of the program. Move it up to call it.');
 const sorted=[...out.filter(f=>f!==main),main];
 sorted.forEach((f,i)=>f.id=i);sorted.stack=fns.stack;sorted.records=fns.records;sorted.fields=fns.fields;
 return sorted;
}
/* Pick the list representation before inlining helpers. A literal with no
   length-changing uses still has its exact length. Copies share the choice
   of representation, never a mutable length. Resolve names within each
   block so unrelated bindings with the same spelling stay independent. */
function inferLists(f,by,fail){
 const members=[];
 const resize=(env,n)=>{const a=env.get(n);if(a)a.dynamic=true};
 function scan(body,outer){
  const env=new Map(outer);
  for(const s of body){
   if(s.k==='vec'&&['append','pop','clear','replace'].includes(s.op))resize(env,s.name);
   if(s.k==='set'&&!s.path&&(['items','do'].includes(s.e.k)||s.e.k==='name'&&env.has(s.e.name)||s.e.k==='call'&&by.get(s.e.name)?.gives))resize(env,s.name);
   each([s.e,s.index,s.items,s.es,s.range,s.whole],x=>{
    if(x.k!=='call')return;
    x.args.forEach((a,i)=>{
     if(a.k!=='name')return;
     const p=by.get(x.name)?.params[i];
     if(x.name==='pop'||p?.list)resize(env,a.name);
     if(p?.exact&&env.get(a.name))env.get(a.name).fixed=true;
    });
   });
   if(s.k==='let'||s.k==='var'){
    const e=s.e,from=e.k==='name'&&env.get(e.name),callee=e.k==='call'&&by.get(e.name);
    const array=e.k==='items'||e.k==='do'&&e.kind==='array'||callee?.gives||callee?.result||from;
    if(s.inferred&&!array)fail('TypeMismatch',s.line,'Initialize '+s.name+' with an array, such as [].');
    if(array&&(!s.type||s.inferred)){
     const a={s,from,dynamic:s.inferred||e.k==='items'&&!e.items.length};
     env.set(s.name,a);members.push(a);
    }else env.delete(s.name);
   }
   if(s.k==='array'||s.k==='vec'&&['list','snapshot','slice'].includes(s.op))env.set(s.name,{});
   for(const b of blocks(s))scan(b,env);
  }
 }
 scan(f.body,f.params.filter(p=>p.type.startsWith('int[')).map(p=>[p.name,{}]));
 for(let i=members.length-1;i>=0;i--){
  const {dynamic,from}=members[i];
  if(dynamic&&from?.s&&!from.fixed)from.dynamic=true;
 }
 for(const a of members){
  const {s,from}=a;
  if(!a.dynamic&&!from?.dynamic)continue;
  a.dynamic=true;f.sugar=true;
  const {k,e,line,name,cells,inferred,cap}=s;
  const init=e.k==='items'?{items:e.items,open:!e.items.length&&!s.inferred}:e.k==='name'?{from:e.name}:{whole:e};
  for(const key of Object.keys(s))delete s[key];
  Object.assign(s,{k:'vec',op:k==='let'&&!cap?'snapshot':'list',line,name,wide:true,frozen:k==='let',...init,
   ...(cap?{cap}:{}),...(cells?{cells}:{}),...(inferred?{typed:true}:{})});
 }
}
/* A function that appends to an array among its parameters, such as push(q: int[100], x: int),
   changes the length of its caller's list, as in Python. Nobody has to say so: p.list marks such
   a parameter. The body of the function takes the place of each call, so the checker sees
   what happens to the length, and nothing new has to be trusted. */
function grow(fns,fail){
 const by=new Map(fns.map(f=>[f.name,f]));if(by.size<fns.length)return fns;
 for(let more=true;more;){
  more=false;
  for(const f of fns)each(f.body,x=>{
   const on=name=>{const p=f.params.find(p=>p.name===name);if(!p||p.list||p.type==='int')return;
    if(p.type.startsWith('text')||p.exact||p.record)fail('Immutable',x.line,p.type.startsWith('text')?'Text is read-only.':'The length of '+name+' is fixed. Only a list, such as '+name+': int[100], gets longer or shorter.');
    p.list=true;more=true};
   if(x.k==='vec'&&['append','pop','clear'].includes(x.op))on(x.name);
   if(x.k==='call'&&x.name==='pop'&&x.args[0]?.k==='name')on(x.args[0].name);
   if(x.k==='call'&&by.has(x.name))by.get(x.name).params.forEach((p,i)=>{if(p.list&&x.args[i]?.k==='name')on(x.args[i].name)});
  });
 }
 for(const f of fns)inferLists(f,by,fail);
 const grows=new Map(fns.filter(f=>f.params.some(p=>p.list)).map(f=>[f.name,f]));if(!grows.size)return fns;
 const main=fns.at(-1);let serial=0;
 if(grows.has(main.name))fail('TypeMismatch',main.line,'The last function gets its input from outside. Give it an array, such as xs: int[100], and copy it with list q: int[100] = xs.');
 for(const f of grows.values()){
  if(f.unit)f.quiet=true;
 }
 const used=new Set(),done=new Map(),active=[],kept=new Map();
 const lists=f=>{const out=new Set(f.params.filter(p=>p.list).map(p=>p.name));each(f.body,x=>{if(x.k==='vec'&&x.op==='list')out.add(x.name)});return out};
 // The body of f without calls of such functions.
 function settle(f){
  if(done.has(f.name))return;
  // It calls itself, maybe through others. Then it stays a function of its own.
  if(active.includes(f.name)){
   if(f.maybe||f.result||f.gives||f.record||f.returns.type!=='int')fail('Unsupported',f.line,f.name+' calls itself and changes the length of a list. Then its result is an int, a bool or nothing.');
   kept.set(f.name,f);return;
  }
  active.push(f.name);
  const mine=lists(f),calls=[];
  each(f.body,x=>{if(x.k==='call'&&grows.has(x.name))calls.push(x)});
  for(const x of calls){
   const g=grows.get(x.name);used.add(x.name);
   if(x.args.length!==g.params.length)fail('Arity',x.line,'Expected '+g.params.length+' arguments.');
   if(x.names)fail('Unsupported',x.line,'Give the arguments of '+x.name+' in order, without names.');
   x.changes=g.params.flatMap((p,i)=>p.type==='int'?[]:[i]);
   g.params.forEach((p,i)=>{const a=x.args[i];if(!p.list)return;
    if(a.k!=='name'||!mine.has(a.name))fail('TypeMismatch',x.line,x.name+' changes the length of '+p.name+'. Give it a list, such as one that starts with list '+(a.k==='name'?a.name:'xs')+': int[100] = [].');
    if(x.args.some((b,j)=>j!==i&&b.k==='name'&&b.name===a.name))fail('Shared',x.line,x.name+' changes '+a.name+', so it cannot get the same list twice.');
   });
   settle(g);
  }
  if(calls.length){
   const taken=new Set(f.params.map(p=>p.name));each(f.body,x=>{if(typeof x.name==='string')taken.add(x.name)});
   const fresh=b=>{let n=b;for(let i=2;taken.has(n);i++)n=b+i;taken.add(n);return n};
   f.body=put(apart(f.body,fresh,fail),f);f.sugar=true;
   if(size(f.body)>6000)fail('Budget',f.line,'Too much code comes from functions that change the length of a list.');
  }
  active.pop();done.set(f.name,true);
  if(kept.has(f.name))return;
  if(grows.has(f.name)&&(f.decreases||some(f.body,x=>x.k==='ensure')))fail('Unsupported',f.line,'A function that changes the length of a list is checked where it is called. Leave out ensure and decreases.');
 }
 const first=(name,line)=>({k:'index',line,name,index:num(0,line)}),cell=(name,e,line,cells)=>({k:'array',line,name,declaration:(cells?.declaration||'int')+'[=1]',...(cells?{cells}:{}),exact:1,type:'int[1]',e}),long=(name,line)=>({k:'call',name:'len',line,args:[id(name,line)]});
 const plain=f=>{const {type,...c}=f.returns;return c.domain?c:undefined};
 /* A function that calls itself cannot take the place of its calls. It gets the whole storage of
    each list, and the length next to it. It returns the new length of the first list. The other
    lengths and its own result go through arrays of one element. */
 function direct(s,g,f){
  const {line}=s,t={...s},all=g.params.flatMap((p,i)=>p.list?[i]:[]),name=i=>s.e.args[i].name,n=++serial,head=[],tail=[];
  const args=s.e.args.map((e,i)=>g.params[i].list?{...e,whole:true}:e);
  if(g===f&&s.k==='return'&&!s.act&&!g.quiet&&all.every(i=>name(i)===g.params[i].name))   // the last thing that it does
   return [...all.slice(1).map(i=>({k:'put',line,name:'$new_'+name(i),index:num(0,line),at:first('$new_'+name(i),line),e:long(name(i),line)})),
    {...t,own:true,e:{...s.e,args:[...args,long(name(all[0]),line),...all.slice(1).map(i=>id('$new_'+name(i),line)),id('$result',line)]}}];
  const extra=[long(name(all[0]),line)];
  for(const i of all.slice(1)){const m='$new'+n+'_'+name(i);head.push({...cell(m,long(name(i),line),line),fits:name(i)});extra.push(id(m,line));tail.push({k:'vec',op:'size',line,name:name(i),e:first(m,line)})}
  const c=plain(g),r='$got'+n;
  if(!g.quiet){head.push(cell(r,c?.bool?{k:'truth',v:false,line}:num(!c||c.domain[0]<=0n&&c.domain[1]>=0n?0:c.domain[0],line),line,c));extra.push(id(r,line));if(!s.act)tail.push({...t,e:first(r,line)})}
  return [...head,{k:'vec',op:'via',line,name:name(all[0]),e:{...s.e,args:[...args,...extra]}},...tail];
 }
 const made=new Map(),adds=[];
 // The function for lists with this much room.
 function fitted(g,rooms,line){
  const key=g.name+' '+rooms;if(made.has(key))return made.get(key);
  let name=g.name;if([...made.keys()].some(k=>k.startsWith(g.name+' ')))name+='_'+rooms.join('_');
  if(made.size>24)fail('Budget',line,'Too many functions change lists with different room.');
  while(name!==g.name&&by.has(name))name+='_';
  made.set(key,name);by.set(name,g);
  const all=g.params.filter(p=>p.list),f={...g,name,body:structuredClone(g.body),params:g.params.map(p=>({...p}))},{line:at}=g,room=new Map(all.map((p,i)=>[p.name,rooms[i]]));
  const end=line=>[...all.slice(1).map(p=>({k:'put',line,name:'$new_'+p.name,index:num(0,line),at:first('$new_'+p.name,line),e:long(p.name,line)})),{k:'return',line,e:long(all[0].name,line)}];
  const back=body=>body.flatMap(s=>{
   if(s.k==='return'&&!s.own)return [...g.quiet?[]:[{k:'put',line:s.line,name:'$result',index:num(0,s.line),at:first('$result',s.line),e:s.e}],...end(s.line)];
   const t={...s};for(const k of ['body','yes','no'])if(Array.isArray(s[k]))t[k]=back(s[k]);
   if(s.arms)t.arms=s.arms.map(a=>({...a,body:back(a.body)}));return [t];
  });
  // What a function without a result does last can be a call of itself.
  const close=body=>{
   const s=body.at(-1);if(!s)return end(at);
   if(s.k==='if')return [...body.slice(0,-1),{...s,yes:close(s.yes),no:close(s.no)}];
   if(s.k==='return')return body;
   if(s.k==='vec'&&s.op==='via'&&s.e.name===g.name&&all.length===1&&s.name===all[0].name)return [...body.slice(0,-1),{k:'return',line:s.line,e:s.e}];
   return [...body,...end(s.line)];
  };
  f.body=back(f.body);if(g.quiet)f.body=close(f.body);
  const kept_=f.body.findIndex(s=>!['require','ensure','decreases'].includes(s.k)),opens=all.map((p,i)=>({k:'vec',op:'open',line:at,name:p.name,e:i?first('$new_'+p.name,at):id('$from_'+p.name,at)}));
  f.body.splice(kept_<0?f.body.length:kept_,0,...opens);
  for(const p of f.params)if(p.list){const R=room.get(p.name);p.type='int['+R+']';p.exact=R;p.declaration=(p.cells?.declaration||'int')+'[='+R+']'}
  const size_=R=>({domain:[0n,BigInt(R)],declaration:'int[0..'+R+']'}),c=plain(g);
  f.params.push({name:'$from_'+all[0].name,original:'len('+all[0].name+')',type:'int',...size_(rooms[0]),hide:true});
  all.slice(1).forEach((p,i)=>f.params.push({name:'$new_'+p.name,original:'len('+p.name+')',exact:1,type:'int[1]',cells:size_(rooms[i+1]),declaration:size_(rooms[i+1]).declaration+'[=1]',hide:true}));
  if(!g.quiet)f.params.push({name:'$result',original:'the result of '+g.name,exact:1,type:'int[1]',...(c?{cells:c}:{}),declaration:(c?.declaration||'int')+'[=1]',hide:true});
  for(const k of ['bool','domain','num','nonzero','floor','ceiling','returns','quiet'])delete f[k];
  Object.assign(f,{type:'int',unit:false,...size_(rooms[0]),sugar:true});
  adds.push(f);rooms_(f,room);return name;
 }
 // Every list has its room. Then each call of a function that calls itself goes to the one for this room.
 function rooms_(f,room){
  each(f.body,x=>{if(x.k==='vec'&&['list','snapshot','slice'].includes(x.op)){if(room.has(x.name)&&room.get(x.name)!==x)room.set(x.name,{twice:[room.get(x.name),x]});else room.set(x.name,x)}});
  const from=new Map(f.params.filter(p=>p.type!=='int').map(p=>[p.name,Number(/\d+/.exec(p.type)?.[0])]));
  const of=(name,most,line)=>{
   const x=room.get(name);if(typeof x==='number')return x;
   if(x.twice){const [a,b]=x.twice.map(y=>typeof y==='number'?y:(room.set(name,y),of(name,most,line)));room.set(name,x);if(a!==b)fail('Unsupported',line,'There are two lists with the name '+name+'. Give them different names.');return a}
   return x.cap??=Math.max(most,from.get(x.from)||0,x.items?.length||0);
  };
  each(f.body,x=>{
   if(x.k!=='call'||!kept.has(x.name)||!x.args.some(a=>a.whole))return;
   const g=kept.get(x.name);x.name=fitted(g,g.params.flatMap((p,i)=>p.list?[of(x.args[i].name,Number(/\d+/.exec(p.type)[0]),x.line)]:[]),x.line);
  });
  each(f.body,x=>{if(x.k==='array'&&x.fits){const R=of(x.fits,1,x.line);x.cells={domain:[0n,BigInt(R)],declaration:'int[0..'+R+']'};x.declaration=x.cells.declaration+'[=1]';delete x.fits}});
 }
 function put(body,f){return body.flatMap(s=>{
  const t={...s};for(const k of ['body','yes','no'])if(Array.isArray(s[k]))t[k]=put(s[k],f);
  if(s.arms)t.arms=s.arms.map(a=>({...a,body:put(a.body,f)}));
  if(s.e?.k!=='call'||!grows.has(s.e.name)){let c=null;each([s.e,s.index,s.es,s.items,s.range],x=>{if(x.k==='call'&&grows.has(x.name))c=x});if(c)fail('Unsupported',c.line,'Call '+c.name+' on a line of its own, or give its result a name first.');return [t]}
  const g=grows.get(s.e.name),{line}=s;
  if(g.quiet&&!s.act)fail('TypeMismatch',line,g.name+' gives no result. Call it on a line of its own.');
  if(kept.has(g.name))return direct(s,g,f);
  const n=++serial,map=new Map([...g.params.map(p=>p.name),...declares(g.body)].map(x=>[x,x+'_'+g.name+n])),head=[];
  g.params.forEach((p,i)=>{
   const e=s.e.args[i];
   if(p.type!=='int'&&e.k==='name')map.set(p.name,e.name);
   else if(p.type!=='int')head.push({k:'let',line,name:map.get(p.name),e});
   else{const {list,...q}=p;head.push({...q,k:'let',line,name:map.get(p.name),original:p.original||p.name,e})}
  });
  const copy=rename(structuredClone(g.body),map).map(x=>x.k==='require'?{...x,k:'assert',line,callee:g.name}:x),{type,...of}=g.returns;
  const last=copy.at(-1),early=copy.slice(0,-1).some(gone)||!!last&&last.k!=='return'&&gone(last),out='result_'+g.name+n,told='the result of '+g.name;
  if(!early){
   if(last?.k!=='return')return g.quiet?[...head,...copy]:fail('MissingReturn',g.line,'Every path of '+g.name+' has to return a value.');
   copy.pop();if(g.quiet)return [...head,...copy];
   if(g.gives||g.result)return [...head,...copy,{...t,e:last.e}];
   return [...head,...copy,{...of,k:'let',type,line,name:out,original:told,e:last.e},...s.act?[]:[{...t,e:id(out,line)}]];
  }
  if(g.gives||g.result)fail('Unsupported',g.line,'A function that changes the length of a list and returns an array has one return, at its end.');
  if(!g.quiet&&!leaves(g.body))fail('MissingReturn',g.line,'Every path of '+g.name+' has to return a value.');
  const flag='done_'+g.name+n;let flags=false;
  const yes=()=>({k:'truth',v:true,line}),set=r=>[...g.quiet||r.bare?[]:[{k:'set',line:r.line,name:out,e:r.e}]];
  // The rest of the body goes into the branches that do not return.
  const flat=list=>{
   const i=list.findIndex(gone);if(i<0)return list;
   const s=list[i],before=list.slice(0,i),rest=list.slice(i+1);
   if(s.k==='return'){if(rest.length)fail('Unreachable',rest[0].line,'A prior statement cannot continue.');return [...before,...set(s)]}
   const over=b=>{
    if(leaves(b)||!rest.length)return flat(b);
    let more=structuredClone(rest);const own=declares(b),clash=[...declares(more)].filter(n=>own.has(n));
    if(clash.length)rename(more,new Map(clash.map(n=>[n,n+'_'+(++serial)])));return flat([...b,...more]);
   };
   if(s.k==='if')return [...before,{...s,yes:over(s.yes),no:over(s.no)}];
   if(s.arms)return [...before,{...s,arms:s.arms.map(a=>({...a,body:over(a.body)}))}];
   flags=true;
   const stop=list=>list.flatMap(s=>s.k==='return'?[...set(s),{k:'set',line:s.line,name:flag,e:yes()},{k:'break',line:s.line}]:!gone(s)?[s]:
    loops.has(s.k)?[{...s,body:stop(s.body)},{k:'if',line:s.line,e:id(flag,line),yes:[{k:'break',line:s.line}],no:[]}]:
    [{...s,...s.yes?{yes:stop(s.yes),no:stop(s.no)}:{},...s.arms?{arms:s.arms.map(a=>({...a,body:stop(a.body)}))}:{}}]);
   const more=flat(rest);
   return [...before,{...s,body:stop(s.body)},...more.length?[{k:'if',line,e:{k:'not',a:id(flag,line),line},yes:more,no:[]}]:[]];
  };
  const inner=flat(copy),start=of.bool?{k:'truth',v:false,line}:num(!of.domain||of.domain[0]<=0n&&of.domain[1]>=0n?0:of.domain[0],line);
  return [...head,...g.quiet?[]:[{...of,k:'var',type,line,name:out,original:told,e:start}],...flags?[{k:'var',line,name:flag,e:{k:'truth',v:false,line}}]:[],...inner,...g.quiet||s.act?[]:[{...t,e:id(out,line)}]];
 })}
 for(const f of fns)if(!grows.has(f.name))settle(f);
 // One that nothing calls is checked by itself, with a copy of any list that it could get.
 const spare=[...grows.values()].filter(f=>!used.has(f.name));spare.forEach(settle);
 // Check each inlined helper under its own termination contract as well. That its appends and pops are fine is up to its callers.
 const claimed=[...grows.values()].filter(f=>used.has(f.name)&&!kept.has(f.name));
 for(const f of [...spare,...claimed]){
  if(kept.has(f.name))continue;if(claimed.includes(f))f.granted=true;
  // Preconditions refer to the caller's original parameters. Keep them at
  // the entry, ahead of the copies used to check the mutable helper body.
  let start=0;while(f.body[start]?.k==='require')start++;
  const requires=f.body.slice(0,start),body=f.body.slice(start);
  const map=new Map(f.params.filter(p=>p.list).map(p=>[p.name,p.name+'_'+f.name]));rename(body,map);
  f.body=[...requires,...f.params.filter(p=>p.list).map(p=>({k:'vec',op:'list',line:f.line,name:map.get(p.name),cap:Number(/\d+/.exec(p.type)[0]),cells:p.cells,from:p.name})),...body];
  if(f.quiet){f.unit=true;delete f.quiet}delete f.returns;f.sugar=true;for(const p of f.params)delete p.list;
 }
 const rest=fns.filter(f=>!kept.has(f.name)&&(!grows.has(f.name)||!used.has(f.name)||f.granted));
 for(const f of rest)rooms_(f,new Map());
 for(const g of kept.values())if(![...made.keys()].some(k=>k.startsWith(g.name+' ')))fitted(g,g.params.filter(p=>p.list).map(p=>Number(/\d+/.exec(p.type)[0])),g.line);
 const out=[...adds,...rest];out.forEach((f,i)=>f.id=i);
 return Object.assign(out,{stack:fns.stack,records:fns.records,fields:fns.fields});
}
const gone=s=>some(s,x=>x.k==='return');
/* A function that returns an array writes it to a place that its caller gives, the last
   parameter. The result is then 0, or the number of elements if that is not fixed. */
function give(fns,fail){
 for(const f of fns)if(f.gives){
  const {n,exact,cells,grid}=f.gives,of=(cells?.declaration||'int'),taken=new Set();let serial=0;
  each(f,x=>{if(typeof x.name==='string')taken.add(x.name)});
  f.params.push({name:'$out',original:'the result of '+f.name,type:'int['+n+']',exact:n,declaration:of+(grid?'[='+grid[0]+'][='+grid[1]+']':'[='+n+']'),...(cells?{cells}:{}),...(grid?{grid}:{}),out:true});
  f.declaration='int';if(!exact)Object.assign(f,{domain:[0n,BigInt(n)],declaration:'int[0..'+n+']'});
  const back=(s,e)=>({k:'return',line:s.line,...(s.implicit?{implicit:true}:{}),e});
  const leave=s=>{
   const {line}=s,e=s.e;if(s.bare)return [s];
   if(e.k==='ternary')return [{k:'if',line,e:e.c,yes:leave({...s,e:e.a}),no:leave({...s,e:e.b})}];
   if(exact)return [{k:'set',line,name:'$out',e,gives:true},back(s,num(0,line))];
   if(e.k==='call'&&fns.some(g=>g.name===e.name&&g.gives&&!g.gives.exact&&g.gives.n===n))return [back(s,{...e,args:[...e.args,id('$out',line)]})];
   if(e.k==='items'&&!e.items.length)return [back(s,num(0,line))];
   const out=[];let from=e;
   if(e.k!=='name'){from=id('$all'+serial++,line);out.push({k:'let',line,name:from.name,e})}
   const at='$at_'+serial++,x='$x_'+serial;
   return [...out,{k:'for',line,name:x,at,from:from.name,hands:true,body:[{k:'put',line,name:'$out',index:id(at,line),at:{k:'index',line,name:'$out',index:id(at,line),say:'an element of the result',over:n},e:id(x,line)}]},back(s,{k:'call',name:'len',line,args:[{...from}]})];
  };
  // In ensure, len(result) is the number of elements. The result itself is an array.
  const count=e=>{
   if(Array.isArray(e))return e.map(count);if(!e||typeof e!=='object')return e;
   if(e.k==='call'&&e.name==='len'&&e.args[0]?.k==='name'&&e.args[0].name==='result')return exact?num(n,e.line):{...id('result',e.line),as:'len(result)'};
   if(e.k==='name'&&e.name==='result')fail('TypeMismatch',e.line,'The result of '+f.name+' is an array. Here only its length can be used: len(result).');
   return Object.fromEntries(Object.entries(e).map(([k,v])=>[k,count(v)]));
  };
  const walk=body=>body.flatMap(s=>{
   if(s.k==='ensure'&&!s.sum)return [{...s,e:count(s.e)}];
   if(s.k==='return')return leave(s);
   const t={...s};for(const k of ['body','yes','no'])if(Array.isArray(s[k]))t[k]=walk(s[k]);
   if(s.arms)t.arms=s.arms.map(a=>({...a,body:walk(a.body)}));return [t];
  });
  f.body=walk(f.body);
 }
}
/* A function that assigns to the elements of an array that it was given changes the array
   of its caller, as in Python. Nobody has to say so: p.changed marks such a parameter, and
   e.changes lists the arguments that a call may change. Two names for one array would make
   that hard to follow, for a reader and for a proof, so the arguments have to be apart. */
function mark(fns,fail,again){
 const by=new Map();
 let hasQuiet=false;
 for(const f of fns){
  const lists=new Map(f.params.filter(p=>p.type!=='int'&&!(p.record&&p.type===p.record)).map(p=>[p.name,p])),calls=[];
  for(const p of f.params){delete p.changed;if(p.list)p.changed=true}   // the length of a list changes as well
  by.set(f.name,f);if(f.quiet)hasQuiet=true;let more=false;
  const touch=(name,line)=>{const p=lists.get(name);if(p&&!p.changed){if(p.type.startsWith('text'))fail('Immutable',line,'Text is read-only.');p.changed=true;more=true}};
  each(f.body,x=>{
   if(x.k==='put'||x.k==='set')touch(x.name,x.line);
   if(x.k==='assign')x.to.forEach(t=>touch(t.name,x.line));
   if(x.k==='call'&&by.has(x.name))calls.push(x);
   if(again)return;
   if(x.k==='return'&&x.bare&&!f.unit&&!f.quiet)fail('TypeMismatch',x.line,'Return a value of type '+(f.declaration||f.type)+'.');
   if(x.k==='return'&&f.quiet&&!x.bare&&!x.implicit)fail('TypeMismatch',x.line,f.name+' has no result type. Write -> int after its arguments to return a number.');
   if(!hasQuiet)return;
   for(const [k,e] of Object.entries(x))if(e?.k==='call'&&by.get(e.name)?.quiet&&!(x.act&&k==='e'))fail('TypeMismatch',e.line,e.name+' gives no result. Call it on a line of its own.');
   if(Array.isArray(x.args)||Array.isArray(x.items)||Array.isArray(x.es))for(const e of [...x.args||[],...x.items||[],...x.es||[]])if(e?.k==='call'&&by.get(e.name)?.quiet)fail('TypeMismatch',e.line,e.name+' gives no result. Call it on a line of its own.');
  });
  do{
   more=false;
   for(const e of calls){
    const at=by.get(e.name).params.flatMap((p,i)=>p.changed&&i<e.args.length?[i]:[]);
    if(at.length)e.changes=at;else delete e.changes;
    for(const i of at)if(e.args[i].k==='name')touch(e.args[i].name,e.line);
   }
  }while(more);
  for(const e of calls)for(const i of e.changes||[])if(e.args[i].k==='name'&&e.args.some((a,j)=>j!==i&&a.k==='name'&&a.name===e.args[i].name))
   fail('Shared',e.line,e.name+' changes '+e.args[i].name+', so it cannot get the same array twice. Copy it first, such as var other = '+e.args[i].name+'.');
 }
}
/* Does a function only move the elements of an array, as a sort does? Then whatever held for
   all of them still holds. Every value that it puts there has to be one that it read there. */
function moves(fns){
 const by=new Map();
 for(const f of fns){
  by.set(f.name,f);const lists=f.params.filter(p=>p.changed);
  for(const p of lists)p.keeps=true;
  for(let again=true;again;){
   again=false;
   for(const p of lists)if(p.keeps){
    const gives=new Map(),other=new Set(f.params.map(q=>q.name)),puts=[];let ok=true;
    each(f.body,x=>{
     if(['let','var','set'].includes(x.k)){if(!gives.has(x.name))gives.set(x.name,[]);gives.get(x.name).push(x.e)}
     else if(x.k==='for'){if(x.from===p.name)gives.set(x.name,gives.get(x.name)||[]);else other.add(x.name)}
     else if(x.k==='unpack')x.names.forEach(n=>other.add(n));
     else if(x.tag==='Ok')other.add(x.name);
     else if(x.k==='put'&&x.name===p.name)puts.push(x.e);
     // append(xs, v) and xs[i] = v put v there. Any other way to fill a list brings elements from elsewhere.
     else if(x.k==='vec'&&x.name===p.name){if(x.op==='append'||x.index!==undefined)puts.push(x.e);else if(!['open','size','via','clear','pop','freeze'].includes(x.op))ok=false}
     else if(!['put','call','name','index'].includes(x.k)&&x.k&&x.name)other.add(x.name);
     if(x.k==='call'&&x.changes)for(const i of x.changes)if(x.args[i].k==='name'&&x.args[i].name===p.name&&!by.get(x.name).params[i].keeps)ok=false;
    });
    const seen=new Set(),own=e=>e.k==='index'?e.name===p.name:e.k==='name'?!other.has(e.name)&&gives.has(e.name)&&(seen.has(e.name)||(seen.add(e.name),gives.get(e.name).every(own))):e.k==='call'&&['min','max'].includes(e.name)&&!by.has(e.name)&&e.args.every(own);
    if(!ok||!puts.every(own)){p.keeps=false;again=true}
   }
  }
 }
}
const changing=x=>some(x,e=>e.k==='call'&&!!e.changes);
/* A call that changes an array stands alone: as a statement, or as the value of let, var, set
   and return. What was read before it in the same line is read into a name first. */
function apart(body,fresh,fail){
 const hold=(e,out)=>{const name=fresh('value');out.push({k:'let',line:e.line,name,e});return id(name,e.line)};
 const still=(e,out)=>some(e,x=>x.k==='index'||x.k==='call')?hold(e,out):e;
 function list(es,out){
  let last=-1;es.forEach((e,i)=>{if(changing(e))last=i});
  return es.map((e,i)=>{const x=split(e,out);return i<last?still(x,out):x});
 }
 function split(e,out,top){
  if(!e||!changing(e))return e;
  if(e.k==='do'){let c=null;each(e,x=>{if(x.changes)c??=x});fail('Unsupported',c.line,c.name+' changes an array. Call it on a line of its own.')}
  if(e.k==='call'){const x={...e,args:list(e.args,out)};return x.changes&&!top?hold(x,out):x}
  if(e.k==='prop'){const x={...e,a:split(e.a,out,true)};return top||!x.a.changes?x:hold(x,out)}
  if(e.k==='binary'){const [a,b]=list([e.a,e.b],out);return {...e,a,b}}
  if(e.k==='items')return {...e,items:list(e.items,out)};
  if(e.k==='index'){const [index,more]=list([e.index,e.more],out);return {...e,index,...(e.more?{more}:{})}}
  if(e.k==='logic'&&changing(e.b)){   // b runs only if a does not decide
   const {line}=e,name=fresh('value'),late=[],b=split(e.b,late,true),a=split(e.a,out,true),me=id(name,line);
   out.push({k:'var',type:'int',domain:[0n,1n],declaration:'bool',bool:true,line,name,e:a},
    {k:'if',line,e:e.op==='and'?me:{k:'not',a:me,line},yes:[...late,{k:'set',line,name,e:b}],no:[]});
   return {...me};
  }
  if(['logic','ternary'].includes(e.k)){
   const first=e.k==='logic'?'a':'c',late=e.k==='logic'?[e.b]:[e.a,e.b];
   if(late.some(changing)){let line=e.line,name='';each(late,x=>{if(x.changes){line=x.line;name=x.name}});fail('Unsupported',line,'This call of '+name+' runs only in some cases, and it changes an array. Put it into an if of its own.')}
   return {...e,[first]:split(e[first],out)};
  }
  if(e.a)return {...e,a:split(e.a,out)};
  return e;
 }
 return body.flatMap(s=>{
  const t={...s},out=[];
  for(const k of ['body','yes','no'])if(Array.isArray(s[k]))t[k]=apart(s[k],fresh,fail);
  if(s.arms)t.arms=s.arms.map(a=>({...a,body:apart(a.body,fresh,fail)}));
  const own=[s.e,s.index,s.at?.index,s.more,s.es,s.items,s.range,s.keeps,s.decreases];
  if(!changing(own))return [t];
  if(s.k==='while'&&!changing([s.keeps,s.decreases])){   // the test is the first thing in each trip
   // What comes before the first such call stays the test, so that a proof can use it.
   const {line}=s,all=ands(s.e),n=all.findIndex(changing),test=all.slice(0,n).reduce((a,b)=>a?{k:'logic',op:'and',a,b,line}:b,null);
   for(const x of all.slice(n)){const e=split(x,out);out.push({k:'if',line,e:{k:'not',a:e,line},yes:[{k:'break',line}],no:[]})}
   const {e,...rest}=s;return [{...rest,...test?{e:test}:{k:'forever'},body:[...out,...t.body]}];
  }
  if(s.k==='if'&&!s.no.length&&ands(s.e).length>1){   // if a and f(xs): is the same as two ifs
   const [first,...more]=ands(s.e),inner=apart([{...s,e:more.reduce((a,b)=>({k:'logic',op:'and',a,b,line:s.line}))}],fresh,fail);
   return apart([{...s,e:first,yes:[{k:'pass',line:s.line}]}],fresh,fail).map((x,i,l)=>i<l.length-1?x:{...x,yes:inner});
  }
  if(['require','ensure','invariant','decreases'].includes(s.k)||changing([s.keeps,s.decreases]))fail('Unsupported',s.line,'A condition that is checked before the program runs cannot change an array. Call the function on a line of its own.');
  if(s.k==='put'){
   const [e,index,more]=list([s.e,s.index,s.more],out);return [...out,{...t,e,index,at:{...s.at,index:structuredClone(index),...(more?{more:structuredClone(more)}:{})},...(more?{more}:{})}];
  }
  if(s.k==='assign'){t.es=list(s.es,out);if(changing(s.to))fail('Unsupported',s.line,'An index cannot change an array here. Give it a name first.');return [...out,t]}
  if(s.range)[t.range[0],t.range[1]]=list(t.range=[...s.range],out);
  if(s.items)t.items=list(s.items,out);
  if(s.k==='vec'&&typeof s.index==='object'&&s.index){const [index,e]=list([s.index,s.e],out);t.index=index;t.e=e}
  else if(s.e)t.e=split(s.e,out,['let','var','set','return'].includes(s.k)&&!s.path);
  return [...out,t];
 });
}
function lower(fns,fail){
 const sigs=new Map(fns.map(f=>[f.name,f]));
 const made=new Map();
 const shape=(n,line)=>{   // an array result travels as a record of its elements
  const name='$int'+n;
  if(!made.has(n)){made.set(n,name);fns.records.set(name,{line,fields:Array.from({length:n},(_,i)=>({name:String(i),type:'int',declaration:'int'}))});fns.fields=true}
  return name;
 };
 for(const f of fns)if(f.result)f.record=shape(f.result,f.line);
 // A pop inside a larger expression. One that is the whole value of a variable needs nothing.
 const popping=x=>x?.k==='call'&&x.name==='pop'&&!sigs.has('pop'),inner=fn=>{const whole=new Set();some(fn.body,x=>{if(['let','var','set','match'].includes(x.k))whole.add(x.e?.k==='prop'?x.e.a:x.e);return false});return some(fn.body,x=>popping(x)&&!whole.has(x))};
 const booleanFields=[...fns.records.values()].some(r=>r.fields.some(f=>f.bool));
 const usesField=x=>x.k==='field'||x.path||x.k==='name'&&x.name.includes('.')||x.k==='call'&&fns.records.has(x.name);
 // Check callers too. A plain integer literal can otherwise slip through
 // a Boolean parameter once its signature has been erased to 0..1.
 const checkCalls=new Set(fns.filter(f=>f.bool||f.result||f.gives||f.params.some(p=>p.bool||p.cells?.bool)).map(f=>f.name));
 for(const fn of fns)if(fn.sugar||fn.result||inner(fn)||changing(fn.body)||some(fn.body,x=>booleanFields&&usesField(x)||x.k==='call'&&checkCalls.has(x.name)))one(fn);
 function one(fn){
  const taken=new Set(fn.params.map(p=>p.name));each(fn.body,x=>{if(typeof x.name==='string')taken.add(x.name);if(typeof x.at==='string')taken.add(x.at)});
  for(const f of fns)taken.add(f.name);
  const made=new Set(),fresh=base=>{let n=base;for(let i=2;taken.has(n);i++)n=base+i;taken.add(n);made.add(n);return n};
  if(changing(fn.body))fn.body=apart(fn.body,fresh,fail);
  const count=new Map(fn.params.map(p=>[p.name,1]));each(fn.body,x=>{const add=n=>count.set(n,(count.get(n)||0)+1);if(['let','var','array','vec','for'].includes(x.k)||x.tag==='Ok')add(x.name);if(x.k==='for'&&x.at)add(x.at)});

  // ---- Loops and jumps. after is what runs once this block ends, or null inside a loop.
  let grown=0;
  const attach=(block,rest)=>{
   if(!rest.length||leaves(block))return block;
   if((grown+=size(rest))>8000)fail('Budget',rest[0].line,'Too many paths lead past break and continue. Move part of the loop into a function.');
   let copy=structuredClone(rest);
   const mine=declares(block),clash=[...declares(copy)].filter(n=>mine.has(n));
   if(clash.length)rename(copy,new Map(clash.map(n=>[n,fresh(n)])));
   return [...block,...copy];
  };
  function cut(body,stop){
   const i=body.findIndex(s=>['break','continue'].includes(s.k)||!loops.has(s.k)&&blocks(s).some(b=>jumps(b)));
   if(i<0)return body;
   const s=body[i],head=body.slice(0,i),rest=body.slice(i+1);
   if(s.k==='break'||s.k==='continue'){
    if(rest.length)fail('Unreachable',rest[0].line,'A prior statement cannot continue.');
    return [...head,...(s.k==='break'?stop():[])];
   }
   const over=b=>cut(attach(b,rest),stop);
   if(s.k==='if')return [...head,{...s,yes:over(s.yes),no:over(s.no)}];
   if(s.arms)return [...head,{...s,arms:s.arms.map(a=>({...a,body:over(a.body)}))}];
   fail('Unsupported',s.line,'Break and continue cannot leave this block.');
  }
  function flow(body,after){
   const out=[];
   for(let i=0;i<body.length;i++){
    const s=body[i];
    // Straight-line statements never need their continuation. Materializing
    // their suffixes was quadratic in the number of statements.
    const next=after&&(s.k==='if'||s.arms||loops.has(s.k))?body.slice(i+1).concat(after):null;
    if(s.k==='break'||s.k==='continue')fail('Syntax',s.line,'Write '+s.k+' inside a loop.');
    if(s.k==='pass')continue;
    if(!loops.has(s.k)){
     const t={...s};
     if(s.k==='if'){t.yes=flow(s.yes,next);t.no=flow(s.no,next)}
     else if(s.arms)t.arms=s.arms.map(a=>({...a,body:flow(a.body,next)}));
     else if(s.body)t.body=flow(s.body,null);
     out.push(t);continue;
    }
    const {line}=s;let inner=s.body,going=null,wrap=b=>b;
    if(jumps(inner,'break')){
     // The rest of the function can take the place of the break, if it is short and returns.
     const n=(function breaks(b){return b.reduce((n,s)=>n+(s.k==='break')+(loops.has(s.k)?0:blocks(s).reduce((n,b)=>n+breaks(b),0)),0)})(inner);
     let busy=false;if(next)each(next,x=>{if(loops.has(x.k)||x.k==='do')busy=true});
     const tail=next&&leaves(next)&&!busy&&size(next)*n<400?flow(next,[]).map(({implicit,...s})=>s):null;
     if(!tail)going=fresh('going');
     inner=cut(inner,()=>tail?copyOf(tail,s):[{k:'set',line,name:going,e:num(0,line)}]);
     if(tail&&s.k==='forever')body=body.slice(0,i+1);   // nothing else comes after this loop
    }else inner=cut(inner,()=>[]);
    inner=flow(inner,null);
    if(going)out.push({k:'var',type:'int',domain:[0n,1n],declaration:'int',line,name:going,e:num(1,line)});
    const go=e=>!going?e:e?{k:'logic',op:'and',line,a:bin('==',id(going,line),num(1,line),line),b:e}:bin('==',id(going,line),num(1,line),line);
    if(s.k==='while'||s.k==='forever'){out.push(going||s.e?{...s,k:'while',e:go(s.e),body:inner}:{...s,body:inner});continue}
    out.push(...counted(s,inner,going?go:null));
   }
   return out;
  }
  function copyOf(tail,near){
   const copy=structuredClone(tail),mine=declares(near),clash=[...declares(copy)].filter(n=>mine.has(n));
   return clash.length?rename(copy,new Map(clash.map(n=>[n,fresh(n)]))):copy;
  }
  // A for loop that needs a counter of its own becomes a while loop.
  function counted(s,body,go){
   const {line}=s,written=writes(body);
   for(const n of [s.name,s.at])if(n&&written.has(n))fail('Immutable',line,'The loop sets '+n+' itself, so the body cannot.');
   const own=n=>{   // one name can serve several loops in a row
    if((count.get(n)||0)<2)return n;
    const m=fresh(n);rename(body,new Map([[n,m]]));return m;
   };
   const up=(name,step)=>leaves(body)?body:[...body,{k:'set',line,name,e:bin(step<0n?'-':'+',id(name,line),num(step<0n?-step:step,line),line)}];
   // Inside the loop the counter has not passed the end yet. counter tells smart.js to look there.
   const loop=(i,test,rest)=>({k:'while',line,counter:{name:i,of:(s.at||s.name)+'@'+line},e:go?go(test):test,body:rest,...(s.hands?{hands:true}:{}),...(s.keeps?{keeps:s.keeps}:{}),...(s.into?{into:s.into}:{})});
   if(s.from&&(s.at||go)){
    const i=s.at?own(s.at):fresh('at'),x={k:'let',line,name:s.name,e:{k:'index',line,name:s.from,index:id(i,line)}},rest=up(i,1n);
    return [{k:'var',counts:true,type:'int',declaration:'int',line,name:i,e:num(0,line)},loop(i,bin('<',id(i,line),{k:'call',name:'len',line,args:[id(s.from,line)]},line),[x,...rest])];
   }
   if(!s.range&&!go)return [{...s,body}];
   let [from,to,step]=s.range||[num(s.start,line),num(s.start+BigInt(s.count),line),1n];
   if(from.k==='num'&&to.k==='num'&&!go){
    const n=step>0n?(to.v-from.v+step-1n)/step:(from.v-to.v-step-1n)/-step,k=fresh('trip');
    if(n>100000n&&!fn.pendingRange)fail('Budget',line,'Too many iterations.');
    const at=step===1n?id(k,line):bin('*',id(k,line),num(step,line),line);
    return [{k:'for',line,name:k,start:0n,count:n>0n?Number(n):0,body:[{k:'let',line,name:s.name,type:'int',e:bin('+',at,from,line)},...body],...(s.keeps?{keeps:s.keeps}:{}),...(s.into?{into:s.into}:{})}];
   }
   const out=[],still=e=>!some(e,x=>x.k&&!['num','name','binary','call'].includes(x.k)||x.k==='name'&&written.has(x.name)||x.k==='call'&&!['len','min','max'].includes(x.name));
   if(!still(to)){const name=fresh('stop');out.push({k:'let',line,name,type:'int',e:to});to=id(name,line)}
   const i=own(s.name),rest=up(i,step);
   if(out.length&&acts(from)){const name=fresh('start');out.unshift({k:'let',line,name,type:'int',e:from});from=id(name,line)}
   const run=loop(i,bin(step>0n?'<':'>',id(i,line),to,line),rest);
   if(from.k==='num')run.counter.start=from.v;
   return [...out,{k:'var',counts:true,type:'int',declaration:'int',line,name:i,e:from},{...run,...(s.into&&step>0n&&still(from)?{since:from}:{})}];
  }

  // ---- Values. Every expression is an integer, a bool (0 or 1), or something else.
  const mismatch=(line,why)=>fail('TypeMismatch',line,why);
  // A Boolean array and an integer array may have the same machine
  // representation. Preserve their distinct types before lowering.
  const sameElements=(a,b,line)=>{
   if(!!a?.bool!==!!b?.bool)mismatch(line,'One of these arrays holds true and false, the other holds numbers.');
  };
  const sourceCells=(e,env)=>e.k==='name'?env.get(e.name)?.cells:e.k==='call'?sigs.get(e.name)?.gives?.cells:natural(e,env);
  // Retain the declared record until its bool fields have been checked. The
  // record pass later flattens those fields into ordinary 0..1 integers.
  const member=(p,name)=>fieldOf(fns.records,p?.record,name);
  const source=(e,env)=>{
   if(e.k==='name'&&e.name.includes('.')){  // a loop hint has joined field names
    const [name,...path]=e.name.split('.');
    return path.reduce(member,env.get(name));
   }
   if(e.k==='name'||e.k==='index')return env.get(e.name);
   if(e.k==='field')return member(source(e.a,env),e.name);
   if(e.k==='call')return sigs.get(e.name)||{record:fns.records.has(e.name)?e.name:e.name==='from_bits'?e.objectType:undefined};
  };
  const kind=(e,env)=>{
   switch(e.k){
    case 'truth':case 'not':case 'logic':return 'bool';
    case 'binary':return ['==','!=','<','<=','>','>='].includes(e.op)?'bool':'int';
    case 'name':{const p=source(e,env);return p?.bool?'bool':p?.kind||'int'}
    case 'ternary':return kind(e.a,env);
    case 'items':return 'array';
    case 'do':return e.kind;
    case 'call':{if(e.name==='pop'&&env.get(e.args[0]?.name)?.cells?.bool)return 'bool';const f=sigs.get(e.name);return f?f.bool?'bool':f.result||f.gives&&e.args.length<f.params.length?'array':f.record?'other':f.type==='text'?'other':'int':fns.records.has(e.name)?'other':'int'}
    case 'pick':{if(e.a.k==='items')return kind(e.a.items[0],env);const f=sigs.get(e.a.name);return (f?.gives?.cells||f?.cells)?.bool?'bool':'int'}
    case 'prop':return kind(e.a,env);
    case 'field':{const f=source(e,env);return f?.bool?'bool':f?.record?'other':f?'int':'field'}
   }
   return e.k==='index'?env.get(e.name)?.record?'other':env.get(e.name)?.cells?.bool?'bool':'int':'int';
  };
  const early=(out,line)=>{if(!out)fail('Unsupported',line,early.says)};early.says='Store this value with let before the test.';
  let grids=0;
  const keep=(e,out,base='value')=>{const name=fresh(base);out.push({k:'let',line:e.line,name,e});return id(name,e.line)};
  // Lower several parts in order. Moving one ahead must not move it past an earlier call.
  function parts(list,env,out,how=value){
   const at=[],done=list.map(e=>{const v=how(e,env,out);at.push(out?.length);return v});
   // A read of an array stays in front of a pop, or of a call that changes an array.
   const reads=e=>some(e,x=>x.k==='index'||x.k==='call'&&x.args.some(a=>env.get(a.name)?.kind==='array'));
   if(out)for(let i=done.length-2,end=out.length;i>=0;i--)if(end>at[i]&&(acts(done[i])||reads(done[i])&&some(out.slice(at[i],end),x=>x.k==='call'&&(x.name==='pop'||x.changes?.length)))){
    const name=fresh('value');out.splice(at[i],0,{k:'let',line:done[i].line,name,e:done[i]});done[i]=id(name,done[i].line);
   }
   return done;
  }
  /* A value on its way into a range, with a way out if it does not fit: one check above
     and one below. The checker removes the ones that are never needed. */
  const wide=(e,p,line,out,how,over,under,no=[])=>{
   const name=fresh('$wide'),group={line,used:false},[lo,hi]=p.domain;
   if(e)out.push({k:'let',type:'int',declaration:'int',line,name,e:{k:'prop',a:e,line,auto:group}});
   const check=(k,limit,yes,no)=>({k:'if',line,auto:{k,limit,how,e:e??id(name,line),into:p===fn?{params:true,declaration:p.declaration}:{name:p.name,declaration:p.declaration},group},e:bin(k==='over'?'>':'<',id(name,line),num(limit,line),line),yes,no});
   const raise=tag=>[{k:'return',line,e:{k:'call',name:'error',line,args:[{k:'name',name:tag,line}]}}];
   return {name,group,first:check('over',hi,over??raise('Overflow'),[]),second:check('under',lo,under??raise('Underflow'),no)};
  };
  const single=(e,out)=>e.k==='name'||e.k==='num'?e:out?keep(e,out):acts(e)||size(e)>24?early(out,e.line):e;
  function number(e,env,out){
   if(kind(e,env)==='bool')mismatch(e.line,'true and false are not numbers. Write 1 if ... else 0.');
   return value(e,env,out);
  }
  function truth(e,env,out){
   const k=kind(e,env);if(k!=='bool')mismatch(e.line,'Expected true, false or a comparison.');
   return value(e,env,out);
  }
  // An expression in its place. A bool becomes 0 or 1.
  function value(e,env,out){const x=plain(e,env,out);return e.within&&!x.within?{...x,within:e.within}:x}
  function plain(e,env,out){
   const {k,line}=e;
   if(k==='fit'){   // fit u8(x): the checker has to prove that x fits
    early(out,line);const name=fresh('value');
    out.push({k:'let',type:'int',domain:e.domain,declaration:e.declaration,line,name,original:'fit '+e.declaration.replace('fit ','')+'('+Num.show(e.a)+')',e:number(e.a,env,out)});return id(name,line);
   }
   if(k==='prop'&&e.fit){early(out,line);const w=wide(number(e.a,env,out),e.fit,line,out,'caller');(fn.asked??=[]).push(w.group);out.push(w.first,w.second);return id(w.name,line)}
   if(k==='truth')return num(e.v?1:0,line);
   if(k==='do'&&e.kind==='int')return value(open(e,env,out),env,out);
   if(k==='num'||k==='name'||k==='any')return e;
   if(k==='ternary'){
    const ka=kind(e.a,env),kb=kind(e.b,env);if(ka!==kb&&![ka,kb].includes('field'))mismatch(line,'Both sides of else need the same type.');
    if(ka==='array'||ka==='other')fail('Unsupported',line,'Choose between integers or bools here. Use if and else for anything else.');
    early(out,line);
    const name=fresh('value'),part=x=>{const inner=[];inner.push({k:'set',line,name,e:value(x,env,inner)});return inner};
    out.push({k:'var',type:'int',declaration:'int',line,name,e:num(0,line)});
    out.push(...branch(e.c,part(e.a),part(e.b),env,line));
    return id(name,line);
   }
   if(kind(e,env)==='bool'&&k!=='call'&&k!=='prop'&&k!=='index'&&k!=='pick'&&k!=='field'){
    early(out,line);const name=fresh('value');
    out.push({k:'var',type:'int',domain:[0n,1n],declaration:'bool',line,name,e:num(0,line)});
    out.push(...branch(e,[{k:'set',line,name,e:num(1,line)}],[],env,line));
    return id(name,line);
   }
   if(k==='items')fail('Unsupported',line,'Give this array a name first, such as let a = [1, 2, 3].');
   if(k==='power'){
    // Retain the base's type, safety and effect obligations even for x**0.
    const a=number(e.a,env,out);if(e.n===0)return a.k==='num'?num(1,line):bin('+',bin('*',a,num(0,line),line),num(1,line),line);
    if(e.n===1)return a;
    const x=single(a,out);let p=x;for(let i=1;i<e.n;i++){p=bin('*',p,x,line);if(e.steps)p=Num.fill(e.steps[i-1],p)}return p;
   }
   if(k==='shift'){
    const a=number(e.a,env,out),d=num(1n<<BigInt(e.n),line);
    if(e.op==='<<')return bin('*',a,d,line);
    const x=single(a,out);return bin('/',bin('-',x,wrap(x,d,line),line),d,line);
   }
   if(k==='mask')return wrap(single(number(e.a,env,out),out),num(e.m,line),line);
   if(k==='index'){
    const grid=env.get(e.name)?.grid;
    if(!grid!==!e.more)mismatch(line,grid?'Name a row and a column, such as '+e.name+'[0][0].':e.name+' has no columns.');
    if(!grid)return {...e,index:number(e.index,env,out)};
    // Each index is checked by itself, so that no row runs over into the next.
    let xs=parts([e.index,e.more],env,out,number);
    if(xs.some(x=>x.k!=='num')){early(out,line);xs=xs.map(x=>single(x,out))}
    const whole=xs.some(x=>x.k!=='num')?{grid:++grids}:{};   // one question about both
    xs.forEach((x,i)=>{
     const outside=x.k==='num'&&(x.v<0n||x.v>=BigInt(grid[i]));if(outside)fail('OutOfBounds',line,'Index is outside every allowed input.');
     if(x.k!=='num')out.push({k:'assert',line,bounds:true,...whole,e:bin('>=',x,num(0,line),line)},{k:'assert',line,bounds:true,...whole,e:bin('<',x,num(grid[i],line),line)});
    });
    const {more,...rest}=e;return {...rest,...whole,index:bin('+',bin('*',xs[0],num(grid[1],line),line),xs[1],line)};
   }
   if(k==='pick'){   // f(n)[i]
    if(kind(e.a,env)!=='array')mismatch(line,e.a.name+' does not return an array.');
    early(out,line);const name=fresh('list');if(loose(e.a))listed(name,e.a,env,out,line);else{const {gives,cells=natural(e.a,env)}=sigs.get(e.a.name)||{};env.set(name,{kind:'array',exact:array(name,e.a,env,out,line,undefined,natural(e.a,env)),cells:gives?.cells||cells,...(gives?.grid?{grid:gives.grid}:{})})}
    return value({k:'index',line,name,index:e.index,...(e.more?{more:e.more}:{})},env,out);
   }
   if(k==='field')return {...e,a:value(e.a,env,out)};
   if(k==='prop')return {...e,a:value(e.a,env,out)};
   if(k==='call'){
    const f=sigs.get(e.name);
    if(pops(e,env)&&!e.top){early(out,line);const name=fresh('last');out.push({k:'let',line,name,e});return id(name,line)}
    if(!f&&e.name==='abs'){
     if(e.args.length!==1)fail('Arity',line,'Expected 1 arguments.');
     const x=single(number(e.args[0],env,out),out);
     return {k:'call',name:'max',line,args:[x,bin('-',num(0,line),x,line)]};
    }
    const arg=(x,i)=>{
     const p=f?f.params[i]:constructorField(fns.records,e,i),kx=kind(x,env);
     if(kx==='array'){
      if((p||!f&&e.name==='sum')&&x.k!=='do'&&!(x.k==='items'&&!x.items.length))
       sameElements(p?.cells,sourceCells(x,env),line);
      if(x.k==='name'){
       if(e.changes?.includes(i)&&env.get(x.name)?.frozen)fail('Immutable',line,e.name+' changes '+x.name+', and '+x.name+' is read-only. Declare it with var.');
       if(p&&String(env.get(x.name)?.grid||'')!==String(p.grid||''))mismatch(line,'Expected '+p.declaration+' for '+p.name+'.');
       return x;
      }
      if(p?.grid)mismatch(line,'Expected '+p.declaration+' for '+p.name+'.');
      early(out,line);const name=fresh('list');
      if(x.k==='items'&&!x.items.length){
       out.push({k:'vec',op:'list',name,line,items:[],wide:true,cells:p?.cells});
       env.set(name,{kind:'array',list:true,cells:p?.cells});
      }else if(loose(x)){
       listed(name,x,env,out,line);
       if(p||!f&&e.name==='sum')sameElements(p?.cells,env.get(name)?.cells,line);
      }
      else array(name,x,env,out,line,undefined,p?.cells);
      return id(name,line);
     }
     if(p&&kx!=='field'&&(kx==='bool')!==!!p.bool)mismatch(line,p.bool?p.name+' of '+e.name+' needs true or false.':'true and false are not numbers. Write 1 if ... else 0.');
     return p||fns.records.has(e.name)?value(x,env,out):number(x,env,out);
    };
    if(!f&&e.name==='sum'){
     if(e.args.length!==1)fail('Arity',line,'Expected 1 arguments.');
     if(kind(e.args[0],env)!=='array')mismatch(line,'Give sum an array.');
     early(out,line);e={...e,args:[arg(e.args[0])]};const total=fresh('total'),item=fresh('item');
     out.push({k:'var',type:'int',declaration:'int',line,name:total,e:num(0,line)},{k:'for',line,name:item,from:e.args[0].name,body:[{k:'set',line,name:total,e:bin('+',id(total,line),id(item,line),line)}]});
     return id(total,line);
    }
    if(!f&&e.name==='len'&&e.args[0]?.k==='name'&&env.get(e.args[0].name)?.grid){
     if(e.args.length!==1)fail('Arity',line,'Expected 1 argument.');
     return num(env.get(e.args[0].name).grid[0],line);
    }
    let i=0;const args=parts(e.args,env,out,x=>arg(x,i++));
    if(!f&&['min','max'].includes(e.name)&&args.length>2)return args.reduce((a,b)=>({k:'call',name:e.name,line,args:[a,b]}));
    return {...e,args};
   }
   if(k==='binary'){
    const [a,b]=parts([e.a,e.b],env,out,number);return {...e,a,b};
   }
   return e;
  }
  /* The statements of a do go in front of what uses its value. Their names get new ones, so
     that they can stand next to any other name. The list that it makes can be called name. */
  function open(e,env,out,name){
   early(out,e.line);
   const map=new Map([...declares(e.body)].map(n=>[n,name&&n===e.e.name?name:n[0]==='$'?fresh(n.slice(1)):made.has(n)||env.has(n)||(count.get(n)||0)>1?fresh(n):n]));
   out.push(...block(flow(rename(structuredClone(e.body),map),null),env,true));
   return rename(structuredClone(e.e),map);
  }
  // pop(xs) inside a larger expression.
  const pops=(e,env)=>e?.k==='call'&&e.name==='pop'&&!sigs.has('pop')&&e.args[0]?.k==='name'&&env.get(e.args[0].name)?.list;
  const wrap=(x,d,line)=>bin('%',bin('+',bin('%',x,d,line),d,line),d,line);
  // A test. Where the right side of and/or needs statements of its own, out must allow them.
  function test(e,env,out){
   const {k,line}=e;
   if(k==='do')return test(open(e,env,out),env,out);
   if(k==='truth')return bin('==',num(0,line),num(e.v?0:1,line),line);
   if(k==='not'){
    if(kind(e.a,env)!=='bool')mismatch(line,'Use not with a comparison or a bool.');
    if(['name','call','prop','index','pick','field'].includes(e.a.k))return bin('==',value(e.a,env,out),num(0,line),line);
    return negate(test(e.a,env,out));
   }
   if(['name','call','prop','index','pick','field','ternary'].includes(k)&&kind(e,env)==='bool')return bin('!=',value(e,env,out),num(0,line),line);
   if(k==='logic'){
    const a=test(e.a,env,out),more=out?[]:null,b=test(e.b,env,more);
    if(!more?.length)return {...e,a,b};
    const name=fresh('value'),both=e.op==='and';
    out.push({k:'var',type:'int',domain:[0n,1n],declaration:'bool',line,name,e:num(both?0:1,line)});
    const settle=[...more,{k:'if',line,e:b,yes:both?[{k:'set',line,name,e:num(1,line)}]:[],no:both?[]:[{k:'set',line,name,e:num(0,line)}]}];
    out.push({k:'if',line,e:a,yes:both?settle:[],no:both?[]:settle});
    return bin('!=',id(name,line),num(0,line),line);
   }
   if(k==='binary'&&kind(e,env)==='bool'){
    const [ka,kb]=[kind(e.a,env),kind(e.b,env)];
    if((ka==='bool'||kb==='bool')&&(ka!==kb||!['==','!='].includes(e.op)))mismatch(line,'Compare a bool only with another bool, using == or !=.');
    const [a,b]=parts([e.a,e.b],env,out);return {...e,a,b};
   }
   if(kind(e,env)==='int'&&!e.within)mismatch(line,'Expected true, false or a comparison.');
   return e;
  }
  const opposite={'==':'!=','!=':'==','>':'<=','>=':'<','<':'>=','<=':'>'};
  const negate=e=>e.k==='logic'?{...e,op:e.op==='and'?'or':'and',a:negate(e.a),b:negate(e.b)}:{...e,op:opposite[e.op]};
  function branch(c,yes,no,env,line){const out=[],e=test(c,env,out);return [...out,{k:'if',line,e,yes,no}]}
  // What the elements of a written array are, when no type says it.
  const natural=(e,env)=>e.k==='items'&&e.items.length&&kind(e.items[0],env)==='bool'?{bool:true,domain:[0n,1n],declaration:'bool'}:undefined;
  function array(name,e,env,out,line,exact,cells){
   if(e.k==='items'){
    if(!e.items.length)mismatch(line,'An array has at least one element. Write list xs = [] for a list that starts empty.');
    if(exact&&exact!==e.items.length)mismatch(line,'Expected '+exact+' elements, found '+e.items.length+'.');
    const n=e.items.length,xs=parts(e.items,env,out,cells?.bool?truth:number);
    if(xs.some(acts))xs.forEach((x,i)=>{if(x.k!=='num')xs[i]=keep(x,out)});
    declare(n);xs.forEach((x,i)=>put(i,x));return n;
   }
   if(e.k==='name'){
    const from=env.get(e.name),n=from?.grid?null:from?.exact;if(!n)mismatch(line,'Only an array of a known size can be copied.');
    if(exact&&exact!==n)mismatch(line,'Expected '+exact+' elements, found '+n+'.');
    cells??=from.cells;if(!!cells?.bool!==!!from.cells?.bool)mismatch(line,'One of these arrays holds true and false, the other holds numbers.');
    declare(n);const at=fresh('at');
    out.push({k:'for',line,name:at,start:0n,count:n,body:[{k:'put',line,name,index:id(at,line),at:{k:'index',line,name,index:id(at,line)},e:{k:'index',line,name:e.name,index:id(at,line)}}]});return n;
   }
   const to=e.k==='call'&&sigs.get(e.name);
   if(to?.gives){
    if(!to.gives.exact)return null;
    if(exact&&exact!==to.gives.n)mismatch(line,'Expected '+exact+' elements, found '+to.gives.n+'.');
    const own=to.gives.cells;cells??=own;if(!!cells?.bool!==!!own?.bool)mismatch(line,'One of these arrays holds true and false, the other holds numbers.');
    // Its elements may not fit the type that is asked for here. Then they go through a copy.
    if(cells&&(!own||own.domain[0]<cells.domain[0]||own.domain[1]>cells.domain[1])){const from=fresh('list');array(from,e,env,out,line);env.set(from,{kind:'array',exact:to.gives.n,cells:own});return array(name,id(from,line),env,out,line,exact,cells)}
    const call=value(e,env,out);declare(to.gives.n);fill(call,name,out);return to.gives.n;
   }
   if(!to?.result)mismatch(line,e.k==='do'?'Expected '+(exact||'a fixed number of')+' elements. The run decides how many this has.':'Expected an array.');
   const n=sigs.get(e.name).result;if(exact&&exact!==n)mismatch(line,'Expected '+exact+' elements, found '+n+'.');
   const got=fresh('result_of_'+e.name);out.push({k:'let',line,name:got,e:value(e,env,out)});
   declare(n);for(let i=0;i<n;i++)put(i,{k:'field',a:id(got,line),name:String(i),line});
   return n;
   function declare(n){out.push({k:'array',blank:true,line,name,exact:n,type:'int['+n+']',declaration:(cells?.declaration||'int')+'[='+n+']',...(cells?{cells}:{}),e:num(!cells||cells.domain[0]<=0n&&cells.domain[1]>=0n?0n:cells.domain[0],line)});return cells}
   function put(i,x){out.push({k:'put',line,name,index:num(i,line),at:{k:'index',line,name,index:num(i,line)},e:x})}
  }
  // The call that puts its array into name.
  function fill(e,name,out){out.push({k:'let',act:true,type:'int',declaration:'int',line:e.line,name:fresh('$done'+e.line),e:{...e,args:[...e.args,id(name,e.line)]}})}
  // An array whose length only the run knows is a list.
  function listed(name,e,env,out,line,s={}){
   if((s.typed||s.cells)&&e.k!=='do')sameElements(s.cells,sourceCells(e,env),line);
   if(e.k==='do'){
    if(s.cap||s.cells){e=structuredClone(e);const v=e.body.find(x=>x.k==='vec');v.cap=s.cap;v.cells=s.cells}
    open(e,env,out,name);const t=env.get(name);
    if(s.typed||s.cells)sameElements(s.cells,t?.cells,line);
    if(s.frozen){out.push({k:'vec',op:'freeze',line,name});env.set(name,{...t,frozen:true})}
    return;
   }
   if(!sigs.get(e.name)?.gives||sigs.get(e.name).gives.exact){   // an array of a known size: the list starts as a copy
    const from=fresh('list'),own=sigs.get(e.name)?.gives?.cells,n=array(from,e,env,out,line);env.set(from,{kind:'array',exact:n,cells:own});
    const cells=s.cells||own;out.push({k:'vec',op:'list',line,name,from,wide:true,cap:s.cap,...(cells?{cells}:{}),frozen:!!s.frozen});
    env.set(name,{kind:'array',list:true,frozen:!!s.frozen,cells});return;
   }
   const {n,cells}=sigs.get(e.name).gives;
   if(s.cap&&s.cap!==n||s.cells&&s.cells.declaration!==cells?.declaration){   // other room, or a type of its own
    const from=fresh('list'),own=s.cells||cells;listed(from,e,env,out,line);out.push({k:'vec',op:'list',line,name,from,cap:s.cap||n,...(own?{cells:own}:{}),frozen:!!s.frozen});
    env.set(name,{kind:'array',list:true,frozen:!!s.frozen,cells:own});return;
   }
   const call=value(e,env,out);
   out.push({k:'vec',op:'list',line,name,cap:n,cells,frozen:!!s.frozen,e:{...call,args:[...call.args,id(name,line)]}});
   env.set(name,{kind:'array',list:true,frozen:!!s.frozen,cells});
  }
  const loose=e=>e.k==='do'||e.k==='call'&&sigs.get(e.name)?.gives?.exact===false&&e.args.length<sigs.get(e.name).params.length;
  function returned(e,env,out,line){   // the elements of an array result
   const n=fn.result;
   sameElements(undefined,sourceCells(e,env),line);
   if(e.k==='call'&&sigs.get(e.name)?.result===n)return value(e,env,out);
   let name=e.k==='name'?e.name:null;
   if(name){const t=env.get(name);if(t?.kind!=='array'||t.grid)mismatch(line,'Expected an array of '+n+' elements.');if(t.exact!==n)mismatch(line,t.exact?'Expected '+n+' elements, found '+t.exact+'.':'Only an array of a known size can be returned.')}
   else array(name=fresh('list'),e,env,out,line,n);
   return {k:'call',name:shape(n,line),line,args:Array.from({length:n},(_,i)=>({k:'index',line,name,index:num(i,line)}))};
  }
  const spoken=new Set(fn.params.map(p=>p.name)),kept=new Set();   // all names so far, and those of arrays
  function block(body,outer,same){
   const env=same?outer:new Map(outer),out=[];
   const inside=(body,name,t)=>{const e=new Map(env);if(name)e.set(name,t||{kind:'int'});return block(body,e)};
   for(let i=0;i<body.length;i++){
    let s=body[i];const {k,line}=s;
    if(k==='froze'){env.set(s.name,{...env.get(s.name),frozen:true});continue}
    /* A list keeps its name to the end of the function, so two branches that declare the same
       name, one of them for a list, need two names. */
    if(!same&&(['let','var','array','for'].includes(k)||k==='vec'&&['list','snapshot','slice'].includes(s.op))){
     const is=k==='vec'||k==='array'||k!=='for'&&kind(s.e,env)==='array';
     if(!env.has(s.name)&&(is?spoken:kept).has(s.name)){
      const map=new Map([[s.name,fresh(s.name)]]);
      if(k==='for')s={...s,name:map.get(s.name),body:rename(structuredClone(s.body),map)};
      else{s={...s,name:map.get(s.name)};body=[...body.slice(0,i+1),...rename(structuredClone(body.slice(i+1)),map)]}
     }
     spoken.add(s.name);if(is)kept.add(s.name);
    }
    // A pop that is the whole value stays where it is.
    if(['let','var','set','match'].includes(k)&&s.e){if(pops(s.e,env))s={...s,e:{...s.e,top:true}};else if(s.e.k==='prop'&&pops(s.e.a,env))s={...s,e:{...s.e,a:{...s.e.a,top:true}}}}
    if(k==='let'||k==='var'||k==='array'){
     const got=kind(s.e,env);
     if(got==='array'||k==='array'&&s.e.k==='items'){
      if(k==='array'&&s.e.k!=='do')sameElements(s.cells,sourceCells(s.e,env),line);
      const rows=s.e.k==='name'&&env.get(s.e.name);
      if(rows?.grid&&(k!=='array'||String(s.grid)===String(rows.grid))){   // a copy of all rows
       const cells=k==='array'?s.cells:rows.cells,low=cells&&(cells.domain[0]>0n||cells.domain[1]<0n)?cells.domain[0]:0n;
       body=[{k:'array',line,name:s.name,type:'int['+rows.exact+']',exact:rows.exact,grid:rows.grid,declaration:(cells?.declaration||'int')+'[='+rows.grid[0]+'][='+rows.grid[1]+']',...(cells?{cells}:{}),e:cells?.bool?{k:'truth',v:false,line}:num(low,line)},
        {k:'set',line,name:s.name,e:s.e},...(k==='let'||s.frozen?[{k:'froze',line,name:s.name}]:[]),...body.slice(i+1)];i=-1;continue;
      }
      if(s.grid||rows?.grid)fail('Unsupported',line,'Start an array of rows from one number, then assign its elements.');
      if(loose(s.e)&&k==='array'&&!s.grid){
       // A fixed array from a list. It has to be proved that the list has as many elements.
       const from=fresh('list');listed(from,s.e,env,out,line,{typed:true,cells:s.cells});const at=fresh('at');
       out.push({k:'assert',line,e:bin('==',{k:'call',name:'len',line,args:[id(from,line)]},num(s.exact,line),line),code:'TypeMismatch',told:'It has to be proved that '+s.name+' gets exactly '+s.exact+' elements here.'},
        {...s,blank:true,declaration:(s.cells?.declaration||'int')+'[='+s.exact+']',e:num(!s.cells||s.cells.domain[0]<=0n&&s.cells.domain[1]>=0n?0n:s.cells.domain[0],line)},
        {k:'for',line,name:at,start:0n,count:s.exact,body:[{k:'put',line,name:s.name,index:id(at,line),at:{k:'index',line,name:s.name,index:id(at,line)},e:{k:'index',line,name:from,index:id(at,line)}}]});
       env.set(s.name,{kind:'array',exact:s.exact,frozen:s.frozen,cells:s.cells});continue;
      }
      if(loose(s.e)){if(k==='array'||s.type)mismatch(line,s.e.k==='do'?'The run decides how many elements this has, so write '+(k==='let'?'let ':'var ')+s.name+' = ... without a type.':s.e.name+' returns '+sigs.get(s.e.name).gives.n+' elements or fewer, so write '+(k==='let'?'let ':'var ')+s.name+' = '+s.e.name+'(...) without a type.');listed(s.name,s.e,env,out,line,{frozen:k==='let'});continue}
      // A copy of an array whose length only the run knows is a list.
      {const from=s.e.k==='name'&&env.get(s.e.name);if(from&&!from.exact&&!from.grid&&!from.text&&k!=='array'&&!s.type){out.push({k:'vec',op:k==='let'?'snapshot':'list',line,name:s.name,from:s.e.name,wide:true});env.set(s.name,{kind:'array',list:true,frozen:k==='let',cells:from.cells});continue}}
      if(k!=='array'&&s.type)mismatch(line,'Expected '+s.declaration+'.');
      const to=s.e.k==='call'&&sigs.get(s.e.name)?.gives,cells=s.cells||(s.e.k==='name'?env.get(s.e.name)?.cells:to?.cells||natural(s.e,env)),n=array(s.name,s.e,env,out,line,s.exact,cells);env.set(s.name,{kind:'array',exact:n,frozen:k==='let'||s.frozen,cells,...(to?.grid?{grid:to.grid}:{})});continue;
     }
     if(k==='array'){out.push({...s,declaration:(s.cells?.declaration||'int')+'[='+s.exact+']',e:(s.cells?.bool?truth:number)(s.e,env,out)});env.set(s.name,{kind:'array',exact:s.exact,grid:s.grid,frozen:s.frozen,cells:s.cells,record:s.record});continue}
     const t={...s};
     if(s.bool||!s.type&&got==='bool'){
      t.e=truth(s.e,env,out);Object.assign(t,{type:'int',domain:[0n,1n],declaration:'bool',bool:true});env.set(s.name,{kind:'bool'});
     }else{
      t.e=s.type&&!s.record?number(s.e,env,out):value(s.e,env,out);
      if(!s.type&&k==='var'&&got!=='other'&&!s.minimum){t.type='int';t.declaration='int';t.inferred=true}
      env.set(s.name,{kind:got==='other'||s.record?'other':'int',record:s.record||source(s.e,env)?.record,domain:s.domain&&s});
      if(s.domain&&t.e.k==='prop'){const w=wide(t.e.a,s,line,out,'caller');(fn.asked??=[]).push(w.group);out.push(w.first,w.second);t.e=id(w.name,line)}
     }
     out.push(t);
    }else if(k==='set'||k==='put'){
     const to=env.get(s.name);
     if(to?.frozen)fail('Immutable',line,'This binding is read-only.');
     const target=s.path?.reduce(member,to);
     const fieldValue=target?.bool?truth:target&&!target.record?number:value;
     if(k==='set'){
      if(to?.kind==='array'){
       if(to.list&&!s.path){   // the elements of another array, and as many
        let from=s.e;if(kind(from,env)!=='array')mismatch(line,'Expected an array.');
        if(from.k==='items'&&!from.items.length){out.push({k:'vec',op:'clear',line,name:s.name});continue}
        if(to.open){
         to.open=false;
         const cells=sourceCells(from,env);
         if(cells?.bool)to.cells=to.decl.cells=cells;
        }
        if(from.k!=='do')sameElements(to.cells,sourceCells(from,env),line);
        if(from.k!=='name'){const name=fresh('list');if(loose(from)){listed(name,from,env,out,line);sameElements(to.cells,env.get(name)?.cells,line)}else array(name,from,env,out,line,undefined,to.cells);from=id(name,line)}
        else if(env.get(from.name)?.grid)mismatch(line,'Expected an array without columns.');
        out.push({k:'vec',op:'copy',line,name:s.name,from:from.name,wide:true});continue;
       }
       const rows=s.e.k==='call'?sigs.get(s.e.name)?.gives?.grid:env.get(s.e.name)?.grid;
       sameElements(to.cells,sourceCells(s.e,env),line);
       if(!to.exact||to.grid&&String(rows)!==String(to.grid)||s.path)mismatch(line,'Assign to one element, such as '+s.name+'[0].');
       // Another array of the same type goes there directly. Anything else may still read the old elements.
       const same=s.e.k==='name'&&s.e.name!==s.name&&env.get(s.e.name),plain=same&&same.exact===to.exact&&!same.grid===!to.grid&&(!to.cells||same.cells&&same.cells.domain[0]>=to.cells.domain[0]&&same.cells.domain[1]<=to.cells.domain[1])&&!!to.cells?.bool===!!same.cells?.bool,g=s.gives&&s.e.k==='call'&&sigs.get(s.e.name)?.gives;
       if(g?.exact&&g.n===to.exact&&String(g.cells?.domain)===String(to.cells?.domain)&&!g.cells?.bool===!to.cells?.bool){fill(value(s.e,env,out),s.name,out);continue}
       const from=plain?s.e.name:fresh('list');if(!plain)array(from,s.e,env,out,line,to.exact,to.cells);
       const at=fresh('at');out.push({k:'for',line,name:at,start:0n,count:to.exact,...(s.gives?{hands:true}:{}),body:[{k:'put',line,name:s.name,index:id(at,line),at:{k:'index',line,name:s.name,index:id(at,line)},e:{k:'index',line,name:from,index:id(at,line)}}]});continue;
      }
      const e=s.path?fieldValue(s.e,env,out):to?.kind==='other'?value(s.e,env,out):to?.kind==='bool'?truth(s.e,env,out):number(s.e,env,out);
      if(to?.domain&&e.k==='prop'){const w=wide(e.a,to.domain,line,out,'caller');(fn.asked??=[]).push(w.group);out.push(w.first,w.second,{...s,e:id(w.name,line)});continue}
      out.push({...s,e});continue;
     }
     let {index,grid}=value({...s.at},env,out);if(acts(index))index=keep(index,out);
     const e=(s.path?fieldValue:to?.cells?.bool?truth:number)(s.e,env,out),{more,...t}=s;
     out.push({...t,index,at:{k:'index',line,name:s.name,index,...(grid?{grid}:{}),...(s.at.over?{say:s.at.say,over:s.at.over}:{})},e});
    }else if(k==='assign'){
     const es=s.es.map(e=>keep(value(e,env,out),out));
     es.forEach((x,i)=>{const kx=kind(s.es[i],env);if(kx==='bool')env.set(x.name,{kind:'bool'})});
     out.push(...block(s.to.map((t,i)=>t.index?{k:'put',line,name:t.name,index:t.index,more:t.more,at:t,e:es[i]}:{k:t.introduces?'var':'set',line,name:t.name,e:es[i]}),env,true));
    }else if(k==='return'){
     if(s.e.k==='ternary'&&!fn.result){
      const side=e=>block([{k:'return',line,e}],env);out.push(...branch(s.e.c,side(s.e.a),side(s.e.b),env,line));continue;
     }
     if(fn.result){out.push({...s,e:returned(s.e,env,out,line)});continue}
     const got=kind(s.e,env);
     if(fn.bool&&!s.implicit&&!(fn.maybe&&s.e.k==='call'&&s.e.name==='error')){
      if(got!=='bool')mismatch(line,fn.name+' returns true or false.');
      if(!['name','call','prop','index','field','truth'].includes(s.e.k)){out.push(...branch(s.e,[{k:'return',line,e:num(1,line)}],[{k:'return',line,e:num(0,line)}],env,line));continue}
     }else if(got==='bool')mismatch(line,'The result is an integer. Write -> bool to return true or false.');
     const e=value(s.e,env,out);
     // The caller of a Result with a range hears about a value outside it.
     if(fn.maybe&&fn.domain&&!fn.bool&&!(e.k==='num'&&e.v>=fn.domain[0]&&e.v<=fn.domain[1])&&!(e.k==='call'&&(e.name==='error'||e.name===fn.name))){
      const w=wide(e.k==='prop'?e.a:e,fn,line,out,'caller');out.push(w.first,w.second,{...s,e:id(w.name,line)});continue;
     }
     out.push({...s,e});
    }else if(k==='if'){
     /* if a and b: where b needs statements of its own, such as the checks of a row and a column,
        is an if inside an if. Then a proof still sees both tests. */
     const all=s.no.length?[]:ands(s.e);
     if(all.length>1){
      const made=all.map(e=>{const more=[];return {more,e:test(e,env,more)}});
      if(made.slice(1).some(m=>m.more.length)){
       let block=inside(s.yes),pending=null;
       for(const {more,e} of made.reverse()){pending=pending?{k:'logic',op:'and',a:e,b:pending,line}:e;if(more.length){block=[...more,{...s,e:pending,yes:block,no:[]}];pending=null}}
       out.push(...pending?[{...s,e:pending,yes:block,no:[]}]:block);continue;
      }
     }
     const e=test(s.e,env,out);out.push({...s,e,yes:inside(s.yes),no:inside(s.no)});
    }else if(k==='while'){
     out.push({...s,e:test(s.e,env,null),...hints(s,env),body:inside(s.body)});
    }else if(k==='for'||k==='forever'){
     if(s.from&&env.get(s.from)?.grid)fail('Unsupported',line,'Loop over the rows and columns with range.');
     out.push({...s,...hints(s,env),body:inside(s.body,s.name,s.from&&env.get(s.from)?.record?{kind:'other',record:env.get(s.from).record}:s.from&&env.get(s.from)?.cells?.bool?{kind:'bool'}:null)});
    }else if(k==='match'){
     const arms=s.arms.map(a=>{
      if(a.tag!=='Ok'||!a.domain)return a;
      // ok(x: u8): a value that does not fit goes to the arm for its error.
      const arm=tag=>{const x=s.arms.find(b=>b.tag===tag)||s.arms.find(b=>b.tag==='_');return x&&structuredClone(x.body)},over=arm('Overflow'),under=arm('Underflow');
      const inner={line:a.line,k:'let',type:'int',domain:a.domain,declaration:a.declaration,name:a.name};
      const w=wide(null,a,a.line,[],'here',over||[],under||[]);w.first.auto.e=w.second.auto.e=s.e;inner.e=id(w.name,a.line);
      let body=[inner,...a.body];
      if(under)body=[{...w.second,no:body}];if(over)body=[{...w.first,no:body}];
      return {tag:'Ok',line:a.line,name:w.name,body};
     });
     out.push({...s,e:value(s.e,env,out),arms:arms.map(a=>({...a,body:inside(a.body,a.tag==='Ok'?a.name:null,{kind:kind(s.e,env)})}))});
    }else if(k==='cases'){
     const what=kind(s.e,env),seen=new Set();if(!['int','bool','field'].includes(what))mismatch(line,'Match an integer or a bool.');
     let x=value(s.e,env,out);if(x.k!=='name'&&x.k!=='num')x=keep(x,out);
     let rest=null;
     s.arms.forEach((a,i)=>{
      if(rest)fail('Unreachable',a.line,'Put case _ last.');
      if(!a.values){rest=a;return}
      for(const v of a.values){
       if((v.k==='truth')!==(what==='bool'))mismatch(a.line,what==='bool'?'Match a bool with case true and case false.':'Match an integer with integers.');
       const key=String(v.v);if(seen.has(key))fail('Duplicate',a.line,'Repeated match arm.');seen.add(key);
      }
     });
     let arms=s.arms.filter(a=>a!==rest);
     if(!rest){if(what!=='bool'||seen.size<2)fail('Unhandled',line,'Handle each possible outcome. Add case _: for every other value.');rest=arms.at(-1);arms=arms.slice(0,-1)}
     else if(what==='bool'&&seen.size===2)fail('Unreachable',rest.line,'Both values are handled above.');
     const tests=a=>a.values.map(v=>bin('==',x,num(v.k==='truth'?v.v?1:0:v.v,a.line),a.line)).reduce((p,q)=>({k:'logic',op:'or',line:a.line,a:p,b:q}));
     out.push(...arms.reduceRight((no,a)=>[{k:'if',line:a.line,e:tests(a),yes:inside(a.body),no}],inside(rest.body)));
    }else if(k==='print'){
     if(s.e&&kind(s.e,env)==='bool')out.push(...branch(s.e,[{k:'print',line,text:'true'}],[{k:'print',line,text:'false'}],env,line));
     else out.push(s.e?{...s,e:value(s.e,env,out)}:s);
    }else if(k==='require'||k==='ensure'||k==='assert'){
     if(s.sum){out.push(s);continue}
     const seen=new Map(env);if(k==='ensure')seen.set('result',{kind:fn.bool?'bool':fn.record?'other':'int',record:fn.record});
     const split=e=>e.k==='logic'&&e.op==='and'?[...split(e.a),...split(e.b)]:[e];
     let tested;
     try{tested=test(s.e,seen,null)}catch(e){
      if(k!=='assert'||!e?.diagnostic||e.message!==early.says)throw e;
      // What an assert adds up is only for the proof. The program never does it.
      const before=[],own=new Set();tested=test(s.e,seen,before);each(before,x=>{if(['let','var','array','for'].includes(x.k)&&x.name)own.add(x.name)});
      if(some(before,x=>x.k==='vec'||x.k==='call'&&sigs.has(x.name)||['set','put'].includes(x.k)&&!own.has(x.name)||x.k==='return'))throw e;
      out.push(...before.map(x=>({...x,proof:true})));
     }
     for(const e of split(tested))out.push({...s,e});
    }else{
     const t={...s};
     if(k==='vec'&&s.op==='slice'&&env.get(s.from)?.kind!=='array')mismatch(line,'Only an array has a slice.');
     if(k==='vec'&&s.op==='slice'&&(env.get(s.from).grid||env.get(s.from).text||env.get(s.from).record))fail('Unsupported',line,'A slice is of an array of integers or bools without columns.');
     if(k==='vec'&&s.whole){listed(s.name,s.whole,env,out,line,s);continue}
     if(k==='vec'&&s.items&&!s.cells&&!s.typed)t.cells=natural({k:'items',items:s.items},env);
     if(k==='vec'&&s.from&&(s.cells||s.typed)&&!!s.cells?.bool!==!!env.get(s.from)?.cells?.bool)mismatch(line,'One of these arrays holds true and false, the other holds numbers.');
     const cells=k!=='vec'?undefined:['list','snapshot','slice'].includes(s.op)?t.cells||env.get(s.from)?.cells:env.get(s.name)?.cells,one=cells?.bool?truth:null;
     if(k==='vec'&&['list','snapshot','slice'].includes(s.op)){
      const open=s.open||!s.typed&&env.get(s.from)?.open;
      env.set(s.name,{kind:'array',list:true,cells,frozen:s.op==='snapshot',...(open&&!cells?{open:true,decl:t}:{})});
     }
     if(s.items)t.items=parts(s.items,env,out,one||number);
     if(s.index&&typeof s.index==='object')t.index=number(s.index,env,out);
     if(s.lo)t.lo=number(s.lo,env,out);if(s.hi)t.hi=number(s.hi,env,out);
     const to=k==='vec'&&env.get(s.name);
     // The first element of [... for ...] says whether this is a list of bools.
     if(s.op==='append'&&to?.open){to.open=false;if(kind(s.e,env)==='bool')to.cells=to.decl.cells={bool:true,domain:[0n,1n],declaration:'bool'};t.e=(to.cells?.bool?truth:number)(s.e,env,out)}
     else if(s.e)t.e=(['open','via','size'].includes(s.op)?number:one||(['append','replace'].includes(s.op)?number:value))(s.e,env,out);
     if(s.body)t.body=inside(s.body);
     out.push(t);
    }
   }
   return out;
  }
  const hints=(s,env)=>({...(s.keeps?{keeps:s.keeps.flatMap(c=>{const split=e=>e.k==='logic'&&e.op==='and'?[...split(e.a),...split(e.b)]:[e];return split(test(c.e,env,null)).map(e=>({...c,e}))})}:{}),...(s.decreases?{decreases:s.decreases.map(e=>number(e,env,null))}:{})});
  const env=new Map();
  for(const p of fn.params)env.set(p.name,{kind:p.record?'other':p.bool?'bool':p.type==='int'?'int':'array',text:p.type.startsWith('text'),exact:p.list?undefined:p.exact,grid:p.grid,record:p.record,cells:p.cells,...(p.list?{list:true}:{})});
  fn.body=block(flow(fn.body,[]),env);
  if(fn.decreases)fn.decreases=fn.decreases.map(e=>number(e,env,null));
 }
}
// An assertion was proved. Nothing is left to do when the program runs.
// An index that may be outside a grid keeps its check.
// A check that is never needed goes away.
const strip=(body,open)=>body.flatMap(s=>s.auto&&s.dead?s.no:[s]).filter(s=>!s.proof&&(s.k!=='assert'||open?.has(s.site))).map(s=>{
 if(s.k==='assert'){const line=s.line;return {k:'if',line,...(s.grid?{}:{guard:s.site}),e:s.e,yes:[],no:[{k:'return',line,e:{k:'call',name:'error',line,site:s.site,check:true,args:[{k:'name',name:s.code||'OutOfBounds',line}]}}]}}
 if(!blocks(s).length)return s;
 const t={...s};for(const k of ['body','yes','no'])if(s[k])t[k]=strip(s[k],open);
 if(s.arms)t.arms=s.arms.map(a=>({...a,body:strip(a.body,open)}));
 return t;
});
// For people: a function that calls itself and changes a list gets the length of it as well.
const plainly=t=>t.replace(/\$from_(\w+)/g,'len($1)');
const given=(f,args)=>args.flatMap((x,i)=>{
 const p=f.params[i];if(p?.out||p?.hide)return [];
 if(!p?.list||!Array.isArray(x))return [x];
 const at=f.params.findIndex(q=>q.hide&&q.original==='len('+p.name+')'),n=at<0?null:args[at];
 return [n===null?x:x.slice(0,Number(Array.isArray(n)?n[0]:n))];
});
return {infer,lower,order,grow,give,mark,moves,strip,plainly,given};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Sugar;
