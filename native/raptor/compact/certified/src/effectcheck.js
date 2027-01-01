/* Source effect bounds. Infer what callers can observe before list-growing
   helpers are specialized or inlined. A returned Result is a value. */
const EffectCheck=(()=>{
'use strict';
const kinds=['read','write','mutate'];
const modifiers=new Set(['halt','nohalt','mayhalt','somehalt','splithalt','finite','forever','open']);

function prepare(rows,fail){
 const contracts=new Map();
 if(!rows.some(r=>r.tok[0]==='@'||!r.indent&&r.tok[0]==='pure'))return {rows,contracts};
 const out=[];
 let pending;
 for(const row of rows){
  const {line,indent}=row;
  let {tok}=row;
  if(tok[0]==='@'){
   if(indent)fail('Syntax',line,'Put an effect declaration directly above a top-level function.');
   if(pending)fail('Duplicate',line,'Give each function one effect declaration.');
   const allow=new Set();
   if(tok[1]==='effects'&&tok[2]==='('&&tok.at(-1)===')'){
    const args=tok.slice(3,-1);
    if(args.length&&args.length%2===0)fail('Syntax',line,'Separate effects with commas.');
    for(let i=0;i<args.length;i+=2){
     const name=args[i];
     if(i&&args[i-1]!==',')fail('Syntax',line,'Separate effects with commas.');
     if(!kinds.includes(name))fail('Effects',line,'Unknown effect '+name+'. Choose read, write or mutate.');
     if(allow.has(name))fail('Duplicate',line,'Repeated effect '+name+'.');
     allow.add(name);
    }
   }else if(tok[1]!=='pure'||tok.length!==2)fail('Syntax',line,'Use @pure or @effects(read, write, mutate).');
   pending={line,allow};
   continue;
  }
  if(!indent&&tok[0]==='pure'){
   if(pending)fail('Duplicate',line,'Give each function one effect declaration.');
   pending={line,allow:new Set()};
   tok=tok.slice(1);
  }
  if(pending){
   const i=modifiers.has(tok[0])?1:0;
   if(indent||tok[i]!=='def'||!tok[i+1]||tok.slice(-3).join(' ')==='-> type :')
    fail('Syntax',pending.line,'Put an effect declaration directly above a runtime function.');
   const name=tok[i+1];
   if(contracts.has(name))fail('Duplicate',line,'Repeated effect contract on '+name+'.');
   contracts.set(name,pending);
   pending=null;
  }
  out.push(tok===row.tok?row:{...row,tok});
 }
 if(pending)fail('Syntax',pending.line,'Expected a function after the effect declaration.');
 return {rows:out,contracts};
}

function check(fns,contracts,fail,ops){
 if(!contracts.size&&!fns.some(f=>f.gives))return;
 // Facts are read, write or the position of a writable array argument.
 // A call propagates an argument effect only when the actual argument is
 // itself a parameter. An array copy, slice or literal is private storage.
 const nodes=new Map(),work=[];
 for(const fn of fns){
  if(nodes.has(fn.name))fail('Duplicate',fn.line,'A function already has this name.');
  const positions=new Map();
  fn.params.forEach((p,i)=>{if(p.type?.includes('['))positions.set(p.name,i)});
  nodes.set(fn.name,{fn,positions,incoming:[],facts:new Map()});
 }
 function add(node,key,line,via,next){
  if(key===undefined||node.facts.has(key))return;
  const fact={node,key,line,via,next};
  node.facts.set(key,fact);
  work.push(fact);
 }
 for(const node of nodes.values()){
  const seen=new WeakSet();
  function visit(x){
   if(!x||typeof x!=='object'||seen.has(x))return;
   seen.add(x);
   const {k,line,name}=x;
   const touch=(a,op)=>add(node,node.positions.get(a),line,op+' '+a);
   if(k==='print')add(node,'write',line,'print');
   if(k==='put'||k==='set')touch(name,'assignment to');
   if(k==='assign')for(const t of x.to)touch(t.name,'assignment to');
   if(k==='vec'&&['append','replace','clear','pop'].includes(x.op))touch(name,x.op);
   if(k==='call'){
    const target=nodes.get(name);
    // give() will append a writable output parameter. A source call must
    // never bind that slot, even in a program without effect declarations.
    if(target?.fn.gives&&x.args.length!==target.fn.params.length)
     fail('Arity',line,'Wrong argument count for '+(target.fn.sourceName||name)+'.');
    if(target)target.incoming.push({caller:node,call:x});
    else if(name==='read_byte'||ops[name]?.io)add(node,'read',line,name);
    else if(name==='write_int')add(node,'write',line,name);
    else if(name==='pop'&&x.args[0]?.k==='name')touch(x.args[0].name,name);
   }
   for(const value of Object.values(x))visit(value);
  }
  visit(node.fn.body);
  visit(node.fn.decreases);
 }
 if(!contracts.size)return;
 // A fact is queued once per function. Cycles, including recursive calls
 // with permuted parameters, settle after at most (arity + 2) facts per node.
 for(const fact of work){
  for(const {caller,call} of fact.node.incoming){
   let key=fact.key;
   if(typeof key==='number'){
    const arg=call.args[key];
    if(arg?.k!=='name')continue;
    key=caller.positions.get(arg.name);
   }
   add(caller,key,call.line,call.name,fact);
  }
 }
 const label=name=>nodes.get(name)?.fn.sourceName||name;
 for(const {fn,facts} of nodes.values()){
  const contract=contracts.get(fn.name);
  if(!contract)continue;
  const inferred=new Set();
  for(const fact of facts.values()){
   const effect=typeof fact.key==='number'?'mutate':fact.key;
   if(!contract.allow.has(effect)){
    const path=[label(fn.name)];
    for(let f=fact;f;f=f.next)path.push(label(f.via)+' (line '+f.line+')');
    fail('Effects',fact.line,label(fn.name)+' does not permit '+effect+'. '+path.join(' -> ')+'.');
   }
   inferred.add(effect);
  }
  fn.effectContract={allowed:[...contract.allow],inferred:kinds.filter(k=>inferred.has(k))};
 }
}
return {prepare,check};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=EffectCheck;
