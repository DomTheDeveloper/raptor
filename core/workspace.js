'use strict';
// Link local Raptor sources through the existing type and safety checker.
// The capability graph describes VM services, not all machine side effects.
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const {Worker,isMainThread,parentPort,workerData}=require('node:worker_threads');
const R=require('../certified/src/engine'),VM=require('../certified/src/vm');
const encode=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?x.toString():x);
const digest=v=>crypto.createHash('sha256').update(encode(v)).digest('hex');
const need=(x,msg)=>{if(!x)throw Error(msg);};
const integer=Number.isSafeInteger;
const io=new Map([['read_byte','Input'],['write_int','Output'],['read_file','Files'],
  ['read_int_file','Files'],['read_int_record','Files']]);

function link(src,allow={}){
  const fns=R.compile(src,{optimize:false});
  const graph=new Map(fns.map(f=>[f.name,{name:f.name,line:f.line,
    params:f.params.map(p=>p.declaration),returns:f.declaration,mode:f.mode,
    calls:[],callers:[],needs:[],slots:f.vectors?.peak||0}]));
  function scan(node,record,seen){
    if(!node||typeof node!=='object'||seen.has(node))return;
    seen.add(node);
    if(node.k==='call'){
      if(io.has(node.name))record.needs.push(io.get(node.name));
      if(graph.has(node.name))record.calls.push(node.name);
    }
    if(node.k==='print')record.needs.push('Output');
    for(const x of Object.values(node))scan(x,record,seen);
  }
  for(const f of fns){
    const record=graph.get(f.name);
    scan([f.body,f.requires,f.assertions],record,new Set());
    // Mutual tail calls can disappear when the frontend inlines a
    // partner's body. Its source still determines this function's result.
    for(const p of f.partners||[])if(graph.has(p.name))record.calls.push(p.name);
    record.calls=[...new Set(record.calls)].sort();
    for(const c of record.calls)graph.get(c).callers.push(f.name);
  }
  const closure=names=>{
    const set=new Set(names);
    for(const n of set){
      need(graph.has(n),'Unknown function '+n);
      for(const c of graph.get(n).calls)set.add(c);
    }
    return [...set].sort();
  };
  // Each service crosses each reverse call edge at most once, including
  // in recursive components. Do not re-traverse every callee for each root.
  const pending=[];
  for(const r of graph.values()){
    r.needs=[...new Set(r.needs)];
    for(const cap of r.needs)pending.push([r,cap]);
  }
  for(const [r,cap] of pending)for(const name of r.callers){
    const caller=graph.get(name);
    if(!caller.needs.includes(cap)){
      caller.needs.push(cap);
      pending.push([caller,cap]);
    }
  }
  for(const r of graph.values())r.needs.sort();
  for(const [n,caps] of Object.entries(allow)){
    need(graph.has(n)&&Array.isArray(caps)&&caps.every(x=>['Input','Output','Files'].includes(x)),
      'Invalid effect contract for '+n);
    for(const cap of graph.get(n).needs)need(caps.includes(cap),n+' requires '+cap);
  }
  const entries=new Map();
  function call(name,args,provide={}){
    if(!entries.has(name)){
      need(graph.has(name),'Unknown entry '+name);
      const compiled=R.compile(src,{entry:name,optimize:false});
      need(compiled.at(-1).name===name,'Wrong entry');
      entries.set(name,compiled);
    }
    let i=0;
    const writes=[],bytes=provide.Input||[];
    need(Array.isArray(bytes)&&bytes.every(x=>integer(x)&&x>=0&&x<=255),'Expected input bytes');
    need(Object.keys(provide).every(x=>['Input','Output','Files'].includes(x)),'Unknown provider');
    need(!provide.Files||(typeof provide.Files==='object'&&!Array.isArray(provide.Files)),'Invalid Files provider');
    const result=VM.execute(entries.get(name),structuredClone(args),{
      fuel:100000,files:new Map(Object.entries(provide.Files||{})),
      readByte:()=>i<bytes.length?bytes[i++]:-1,
      writeInt:x=>{if(provide.Output==='fail')return false;writes.push(String(x));return true;},
      writeLine:x=>{if(provide.Output==='fail')throw Error('write failed');writes.push(x);}
    });
    need(result.ok,name+' failed with '+result.code+' at line '+result.line);
    return {value:result.value,writes};
  }
  return {graph,closure,call};
}

function property(t,call){
  const {ranges,seed=1,cases=100}=t;
  need(integer(seed)&&integer(cases)&&cases>0&&cases<=100000,'Invalid seed or sample count');
  need(Array.isArray(ranges)&&ranges.every(([a,b])=>integer(a)&&integer(b)&&a<=b&&b-a<4294967296),'Invalid ranges');
  let state=seed>>>0;
  const next=()=>state=(Math.imul(1664525,state)+1013904223)>>>0;
  const fails=args=>call(t.property,args,t.provide).value!==1n;
  for(let i=0;i<cases;i++){
    const args=ranges.map(([a,b])=>a+Math.floor(next()/4294967296*(b-a+1)));
    if(!fails(args))continue;
    const original=args.slice();
    // Try the nearest allowed zero, then progressively smaller changes.
    for(let j=0;j<args.length;j++){
      const [lo,hi]=ranges[j],target=Math.min(hi,Math.max(lo,0));
      for(let step=args[j]-target;step;step=Math.trunc(step/2)){
        const probe=args.slice();
        probe[j]-=step;
        if(Math.abs(probe[j]-target)<Math.abs(args[j]-target)&&
           probe[j]>=lo&&probe[j]<=hi&&fails(probe))args[j]=probe[j];
      }
    }
    return {ok:false,seed,index:i,original,counterexample:args};
  }
  return {ok:true,seed,cases};
}

function explore(t,call){
  const {initial,actions,limit=10000,invariant,step}=t;
  need(integer(initial)&&integer(limit)&&limit>0&&limit<=1000000&&Array.isArray(actions)&&
    actions.length>0&&actions.every(integer),'Invalid finite model');
  const q=[{state:initial,parent:-1}],seen=new Set([initial]);
  let edges=0;
  for(let i=0;i<q.length;i++){
    const state=q[i].state;
    if(call(invariant,[state]).value!==1n){
      const trace=[];
      for(let j=i;j>=0;j=q[j].parent)trace.push({state:q[j].state,action:q[j].action});
      return {ok:false,verdict:'violated',trace:trace.reverse()};
    }
    for(const action of actions){
      const x=call(step,[state,action]).value;
      need(typeof x==='bigint'&&integer(Number(x)),'State must be an exact safe integer');
      edges++;
      const n=Number(x);
      if(seen.has(n))continue;
      if(q.length>=limit)return {ok:false,verdict:'inconclusive',states:q.length,limit};
      seen.add(n);q.push({state:n,parent:i,action});
    }
  }
  return {ok:true,verdict:'exhaustive',states:q.length,edges};
}
function check(t,project){
  need(['property','step','entry'].filter(k=>Object.hasOwn(t,k)).length===1,
       'Supply exactly one of entry, property or step');
  if(t.property)return property(t,project.call);
  if(t.step){
    for(const n of [t.step,t.invariant])need(project.graph.get(n)?.needs.length===0,'Model requires pure VM services');
    return explore(t,project.call);
  }
  need(integer(t.expect)||(typeof t.expect==='string'&&/^[+-]?[0-9]+$/.test(t.expect)),
       'Supply an expected integer');
  need(t.writes===undefined||(Array.isArray(t.writes)&&t.writes.every(x=>typeof x==='string')),
       'Expected writes must be a list of strings');
  const {value,writes}=project.call(t.entry,t.args,t.provide);
  return {ok:value===BigInt(t.expect)&&(t.writes===undefined||encode(t.writes)===encode(writes)),value,writes};
}
function dependencies(t){
  return t.property?[t.property]:t.step?[t.step,t.invariant]:[t.entry];
}
function version(){
  const src=path.resolve(__dirname,'../certified/src');
  return digest([process.version,fs.readFileSync(__filename,'utf8'),
    ...fs.readdirSync(src).filter(n=>/\.(js|rap)$/.test(n)).sort().map(n=>[n,fs.readFileSync(path.join(src,n),'utf8')])]);
}
async function suite(manifest,{jobs=1,cache,only,timeout=30000}={}){
  need(integer(jobs)&&jobs>0&&jobs<=32&&integer(timeout)&&timeout>0&&timeout<=2147483647,'Invalid workers or timeout');
  const cfg=JSON.parse(fs.readFileSync(manifest,'utf8'));
  const src=cfg.sources.map(n=>fs.readFileSync(path.resolve(path.dirname(manifest),n),'utf8')).join('\n');
  const project=link(src,cfg.allow);
  const tests=cfg.tests.filter(t=>!only||t.name===only);
  need(tests.length&&new Set(tests.map(t=>t.name)).size===tests.length&&tests.every(t=>typeof t.name==='string'&&t.name),'Missing or duplicate test');
  // Include the entire program for syntax beyond simple top-level definitions.
  // Always recheck the entire program, even if every test result is reusable.
  const lines=src.split('\n'),defs=[...project.graph.values()].sort((a,b)=>a.line-b.line);
  const starts=new Set(defs.map(r=>r.line));
  const simple=lines.every((s,i)=>!s.trim()||/^\s|^#/.test(s)||starts.has(i+1));
  const sourceOf=new Map(defs.map((f,i)=>[f.name,lines.slice(f.line-1,(defs[i+1]?.line||lines.length+1)-1).join('\n').trim()]));
  const compiler=cache&&version(),results=[],queue=[];
  if(cache)fs.mkdirSync(cache,{recursive:true});
  for(const [i,t] of tests.entries()){
    const deps=project.closure(dependencies(t));
    // A caller outside the closure may supply the evidence for a helper's
    // inferred signature. Reuse only when its checked contract still agrees.
    const key=cache&&digest([compiler,t,simple?deps.map(n=>{
      const {params,returns,mode}=project.graph.get(n);
      return [n,sourceOf.get(n),params,returns,mode];
    }):src]);
    const file=cache&&path.resolve(cache,key+'.json');
    if(file&&fs.existsSync(file)){
      try{
        const saved=JSON.parse(fs.readFileSync(file,'utf8'));
        const r=saved?.result;
        if(r?.ok===true&&r.key===key&&r.name===t.name&&saved.digest===digest(r)){
          if(t.entry)r.value=BigInt(r.value);
          results[i]={...r,reused:true};continue;
        }
      }catch(e){
        if(!(e instanceof SyntaxError)&&e.code!=='ENOENT')throw e;
      }
    }
    queue.push({i,t,key,file});
  }
  // Structured worker lifetime. No runner survives the enclosing suite.
  const workers=new Set();
  let cursor=0;
  async function worker(){
    if(cursor===queue.length)return;
    const w=new Worker(__filename,{workerData:src});
    workers.add(w);
    while(cursor<queue.length){
      const {i,t,key,file}=queue[cursor++];
      const result=await new Promise((resolve,reject)=>{
        const timer=setTimeout(()=>finish(Error('Timeout in '+t.name)),timeout);
        function finish(err,msg){
          clearTimeout(timer);w.off('error',fail);w.off('message',receive);w.off('exit',exit);
          if(err)reject(err);else resolve(msg);
        }
        function fail(err){finish(err);}
        function exit(){finish(Error('Worker stopped'));}
        function receive(msg){finish(null,msg);}
        w.once('error',fail);w.once('message',receive);w.once('exit',exit);w.postMessage(t);
      });
      results[i]={name:t.name,...result,key};
      if(file&&result.ok){
        const tmp=file+'.'+process.pid+'.'+i;
        fs.writeFileSync(tmp,encode({result:results[i],digest:digest(results[i])}));fs.renameSync(tmp,file);
      }
    }
  }
  try{await Promise.all(Array.from({length:jobs},worker));}
  finally{await Promise.all([...workers].map(w=>w.terminate()));}
  return {ok:results.every(x=>x.ok),results};
}
if(!isMainThread){
  const project=link(workerData);
  parentPort.on('message',t=>{
    try{parentPort.postMessage(check(t,project));}
    catch(e){parentPort.postMessage({ok:false,error:e.message});}
  });
}else if(require.main===module){
  const [op,file,arg]=process.argv.slice(2);
  (async()=>{
    if(op==='suite')return suite(file,JSON.parse(arg));
    const {graph}=link(fs.readFileSync(file,'utf8'));
    if(arg)need(graph.has(arg),'Unknown function '+arg);
    return arg?graph.get(arg):[...graph.values()];
  })().then(x=>{console.log(encode(x));if(x.ok===false)process.exitCode=1;})
    .catch(e=>{console.error(e.message);process.exitCode=1;});
}
module.exports={link,suite,check};
