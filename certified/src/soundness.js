'use strict';
if(require.main===module)require('./plugins.js').commandLine();
// Project source-shaped checked IR into the small, executable semantics in
// Core.lean. Only numeric literals and closed constructor names reach Lean.
// A refusal never falls back to a VM check or to an optimized expression.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const cp=require('node:child_process'),crypto=require('node:crypto');
const hash=s=>crypto.createHash('sha256').update(s).digest('hex');
const ops=new Map(Object.entries({'+':'add','-':'sub','*':'mul','/':'quot','%':'rem'}));
const tests=new Map(Object.entries({'==':'eq','!=':'ne','<':'lt','>':'gt','<=':'le','>=':'ge'}));
const list=items=>'['+items.join(', ')+']';
function project(program,fail){
 const functions=new Map(program.map(f=>[f.name,f]));
 let nodes=0;
 const models=[];
 function need(ok,x,what){
  if(!ok)fail('ProofUnsupported',x?.line||1,'Outside the checked Lean core: '+what+'.');
 }
 function shape(e,kind,keys){
  need(e?.k===kind,e,'expected '+kind);
  for(const key of Object.keys(e))
   need(key==='k'||key==='line'||key==='site'||keys.includes(key)||e[key]===undefined,e,kind+' with '+key);
 }
 function term(name,...parts){
  if(++nodes>4096)fail('ProofBudget',1,'The expanded proof term exceeds 4,096 nodes.');
  return '('+name+' '+parts.join(' ')+')';
 }
 function literal(n,at){
  need(typeof n==='bigint'&&n.toString().length<=1024,at,'non-integer or large literal');
  return term('.lit','('+String(n)+')');
 }
 function at(name,ctx,x){
  const i=ctx.names.indexOf(name);
  need(i>=0,x,'out-of-scope or mutable value');
  return term('.slot',i);
 }
 function buf(name,ctx,x){
  need(ctx.arrays.has(name),x,'unknown array');
  return ctx.arrays.get(name);
 }
 const push=(ctx,...names)=>({...ctx,names:[...names,...ctx.names]});
 const named=(e,name)=>{shape(e,'name',['name']);need(e.name===name,e,'unexpected binding')};
 const plainVar=(s,kind)=>{
  shape(s,kind,['name','type','declaration','e','inferred','counts']);
  need(s.type==='int'&&(!s.declaration||s.declaration==='int'),s,'bounded local');
 };
 function expr(e,ctx){
  switch(e.k){
   case 'num':shape(e,'num',['v']);return literal(e.v,e);
   case 'name':shape(e,'name',['name']);return at(e.name,ctx,e);
   case 'index':{
    shape(e,'index',['name','index']);
    shape(e.index,'num',['v']);
    need(typeof e.index.v==='bigint'&&e.index.v>=0n&&e.index.v<=1000000n,e,'dynamic index');
    return term('.read',buf(e.name,ctx,e),e.index.v);
   }
   case 'binary':
    shape(e,'binary',['a','b','op']);
    need(ops.has(e.op),e,'operator '+e.op);
    return term('.bin','.'+ops.get(e.op),expr(e.a,ctx),expr(e.b,ctx));
   case 'call':{
    shape(e,'call',['name','args','fits']);
    need(!e.fits?.some(Boolean),e,'call contract');
    if(e.name==='len'){
     need(e.args.length===1,e,'length arity');
     shape(e.args[0],'name',['name']);
     return term('.size',buf(e.args[0].name,ctx,e));
    }
    if(e.name==='min'||e.name==='max'){
     need(e.args.length===2,e,'min/max arity');
     return term('.bin',e.name==='min'?'.lo':'.hi',expr(e.args[0],ctx),expr(e.args[1],ctx));
    }
    // A helper body runs in a fresh scope. Eagerly bind all actuals,
    // including unused ones, from left to right in the caller's scope.
    const g=functions.get(e.name);
    need(g&&program.indexOf(g)<ctx.index&&g.params.length===e.args.length&&
      g.params.every(p=>p.type==='int'&&!p.nonzero&&!p.domain&&p.floor==null&&p.ceiling==null),e,'recursive, array or constrained helper');
    const args=e.args.map((x,i)=>expr(x,push(ctx,...Array(i).fill(null))));
    const inner={index:program.indexOf(g),names:g.params.map(p=>p.name).reverse(),arrays:new Map()};
    return args.reduceRight((body,x)=>term('.bind',x,body),block(g.body,inner));
   }
   default:need(false,e,e.k);
  }
 }
 function branch(e,ctx,yes,no){
  shape(e,'binary',['op','a','b']);
  need(tests.has(e.op),e,'condition');
  let {a,b}=e;
  // Refine a lower bound only on the edge where the comparison implies
  // it. Empty lists are possible in the other branch.
  if(a.k==='call'&&a.name==='len'&&b.k==='num'&&typeof b.v==='bigint'&&
     b.v>=0n&&b.v<=1000000n&&(!['==','!='].includes(e.op)||b.v===0n)){
   shape(a,'call',['name','args']);
   shape(b,'num',['v']);
   need(a.args.length===1,a,'length arity');
   shape(a.args[0],'name',['name']);
   const j=buf(a.args[0].name,ctx,a);
   const limit=Number(b.v)+(['>=','<'].includes(e.op)?0:1);
   const [long,short]=['>','>=','!='].includes(e.op)?[yes,no]:[no,yes];
   return term('.ifLong',j,limit,long(ctx),short(ctx));
  }
  if(a.k==='num'&&a.v===0n)[a,b]=[b,a];
  if(['==','!='].includes(e.op)&&a.k==='name'&&b.k==='num'&&b.v===0n){
   shape(b,'num',['v']);
   const [z,nz]=e.op==='=='?[yes,no]:[no,yes];
   return term('.splitZero',expr(a,ctx),z(ctx),nz(push(ctx,a.name)));
  }
  return term('.branch','.'+tests.get(e.op),expr(e.a,ctx),expr(e.b,ctx),yes(ctx),no(ctx));
 }
 // A loop has one integer state and no jumps. The source body either
 // assigns it once or keeps it. The loop environment is [item, acc, ...].
 function step(stmts,ctx,acc){
  if(!stmts.length)return at(acc,ctx);
  const [s,...rest]=stmts;
  if(s.k==='let'){
   plainVar(s,'let');
   return term('.bind',expr(s.e,ctx),step(rest,push(ctx,s.name),acc));
  }
  need(!rest.length,s,'multiple updates in one trip');
  if(s.k==='if'){
   shape(s,'if',['e','yes','no']);
   return branch(s.e,ctx,y=>step(s.yes,y,acc),n=>step(s.no,n,acc));
  }
  shape(s,'set',['name','e']);need(s.name===acc,s,'second loop state');
  return expr(s.e,ctx);
 }
 function reduction(seed,tail,ctx){
  const acc=seed.name,init=expr(seed.e,ctx);
  if(tail[0].k==='for'){
   const loop=tail[0];
   shape(loop,'for',['from','name','body','start','count']);
   const body=step(loop.body,push(ctx,loop.name,acc),acc);
   if(loop.from)return term('.fold',buf(loop.from,ctx,loop),init,body);
   need(Number.isSafeInteger(loop.count)&&loop.count>=0,loop,'trip count');
   return term('.range',literal(loop.start,loop),literal(loop.start+BigInt(loop.count),loop),init,body);
  }
  // Recognize precisely the counter generated for range(start, stop).
  // Checking the stop in the outer scope rules out mutable bounds.
  const [index,loop]=tail,inc=loop.body.at(-1);
  plainVar(index,'var');
  shape(loop,'while',['counter','e','body']);
  shape(loop.e,'binary',['op','a','b']);
  need(loop.counter?.name===index.name&&loop.e.op==='<'&&
    index.name!==acc&&![acc,index.name].some(n=>ctx.names.includes(n)),loop,'non-canonical range');
  named(loop.e.a,index.name);
  shape(inc,'set',['name','e']);
  shape(inc.e,'binary',['op','a','b']);
  named(inc.e.a,index.name);
  shape(inc.e.b,'num',['v']);
  need(inc.name===index.name&&inc.e.op==='+'&&inc.e.b.v===1n,inc,'range stride');
  return term('.range',expr(index.e,ctx),expr(loop.e.b,ctx),init,
    step(loop.body.slice(0,-1),push(ctx,index.name,acc),acc));
 }
 function block(stmts,ctx){
  const [s,...rest]=stmts;
  need(s,s,'missing result');
  if(s.k==='return'){
   shape(s,'return',['e']);
   need(!rest.length,s,'unreachable statements');
   return expr(s.e,ctx);
  }
  if(s.k==='if'){
   shape(s,'if',['e','yes','no']);
   const arm=body=>c=>{
    need(!body.length||!rest.length||body.at(-1).k==='return',s,'branch join with locals');
    return block(body.length?body:rest,c);
   };
   return branch(s.e,ctx,arm(s.yes),arm(s.no));
  }
  need(s.k==='let'||s.k==='var',s,'statement '+s.k);
  plainVar(s,s.k);
  const width=s.k!=='var'?0:rest[0]?.k==='for'?1:rest[0]?.counts&&rest[1]?.k==='while'?2:0;
  const value=width?reduction(s,rest,ctx):expr(s.e,ctx);
  return term('.bind',value,block(rest.slice(width),push(ctx,s.name)));
 }
 need(program.length,{},'empty program');
 for(const [index,f] of program.entries()){
  need(f.type==='int'&&f.mode==='finite'&&!f.unit&&!f.maybe&&!f.gives&&!f.fields&&!f.result&&
   !f.externalIO&&!f.failures.length&&!f.resources&&!f.assertions.length&&!f.requires.length&&
   !f.when&&!f.num&&!f.wraps&&!f.customPolicy&&!f.returns.num&&!f.returns.nonzero&&
   (!f.returns.domain||f.returns.bool),f,'effects, obligations or non-core result');
  const bounds=[],nz=[],scalars=[],buffers=[],names=[],arrays=new Map();
  for(const [i,p] of f.params.entries()){
   need(!p.changed&&!p.out&&!p.grid&&!p.num&&!p.wraps&&!p.cells,f,'non-plain or mutable parameter');
   if(p.type==='int'){
    const lo=p.floor??p.domain?.[0],hi=p.ceiling??p.domain?.[1];
    nz.push(!!p.nonzero||lo>0n||hi<0n);
    scalars.push(i);
    names.push(p.name);
   }else{
    need(/^int\[\d+\]$/.test(p.type)&&Number.isSafeInteger(p.exact??0)&&(p.exact??0)>=0,f,'array type');
    arrays.set(p.name,buffers.length);
    buffers.push(i);
    bounds.push(p.exact??0);
   }
  }
  const body=block(f.body,{index,names,arrays});
  models.push({name:f.name,bounds,nz,scalars,buffers,boolean:!!f.returns.bool,body});
 }
 return {models,nodes};
}

function sample(R,source,json,entry){
 if(json.length>16384)throw Error('Sample too large for kernel evaluation.');
 const args=R.readArgs(json);
 const number=x=>{
  if(typeof x!=='bigint'&&!(typeof x==='string'&&/^[+-]?[0-9]+$/.test(x)))
   throw Error('Expected an integer in the sample.');
  const n=String(BigInt(x));
  if(n.length>1024)throw Error('Sample integer too large.');
  return '('+n+')';
 };
 const env=list(entry.scalars.map(i=>number(args[i])));
 const arrays=list(entry.buffers.map(i=>{
  if(!Array.isArray(args[i])||args[i].length>256)throw Error('Expected an array of at most 256 sample integers.');
  return list(args[i].map(number));
 }));
 let trips=0;
 const r=R.run(source,args,{trip:()=>++trips>4096});
 if(!r.ok)throw r;
 return {env,arrays,value:number(r.value)};
}

// The matcher only proposes a lemma. Lean checks that the two programs
// we actually supplied match its conclusion, including the emitted value.
function strategy({body,optimized}){
 if(body===optimized)return {proof:'rfl'};
 const bound=body.match(/^\(\.bind \(\.range \(\.lit \(0\)\) \(\.(?:lit \((\d+)\)|slot (\d+))\) /);
 if(bound&&body.endsWith(' (.lit (0)) (.bin .add (.slot 1) (.bin .mul (.slot 0) (.slot 0)))) (.slot 0))')){
  if(bound[1]!==undefined)return {squares:true,proof:'(square_const '+bound[1]+' B ρ).trans (by rfl)'};
  return {squares:true,proof:'square_dynamic '+bound[2]+' B ρ'};
 }
 // Includes exact arithmetic on constants. Failure to establish equality
 // by reduction makes the entire request fail.
 return {proof:'rfl'};
}
function theory(squares){
 const read=p=>fs.readFileSync(path.resolve(__dirname,'../../proofs',p),'utf8');
 const core=read('soundness/Core.lean');
 if(!squares)return core;
 // Inline the dependencies to produce one standalone, replayable proof.
 return [core,read('functional/RangeSums.lean').replace(/^import Std\n/,''),
  read('soundness/Squares.lean').replace(/^import proofs\.(soundness\.Core|functional\.RangeSums)\n/gm,'')].join('\n');
}

function prove(file,{args,output}){
 const R=require('./engine.js'),raw=fs.readFileSync(file,'utf8');
 const source=require('./bring.js')(raw,file);
 const {models,nodes,optimizedNodes}=R.proofTerm(source);
 const example=args===undefined?null:sample(R,source,args,models.at(-1));
 const strategies=models.map(strategy);
 const core=theory(strategies.some(s=>s.squares));
 const digest=hash(source),manifest=hash(JSON.stringify(models));
 const lines=[core,'-- Expanded Raptor source SHA-256 '+digest,'-- Projection SHA-256 '+manifest,
  'namespace Raptor.Generated','open Raptor.Core','set_option maxRecDepth 4096',
  'set_option maxHeartbeats 1000000'];
 for(const [i,m] of models.entries()){
  const name='program'+i;
  lines.push('def '+name+' : Term := '+m.body,
   'theorem '+name+'_sound : Sound '+list(m.bounds)+' '+list(m.nz)+' '+name+' := sound (by decide)');
  lines.push('def '+name+'_vm : Term := '+m.optimized,
   'theorem '+name+'_same (B : Buffers) (ρ : Env) : eval B ρ '+name+' = eval B ρ '+name+'_vm := '+strategies[i].proof,
   'theorem '+name+'_vm_sound : Sound '+list(m.bounds)+' '+list(m.nz)+' '+name+'_vm := optimized_sound '+name+'_sound '+name+'_same');
  if(m.boolean)lines.push(
   'theorem '+name+'_bool (B : Buffers) (ρ : Env) (v : Int) (h : eval B ρ '+name+'_vm = some v) : v = 0 ∨ v = 1 :=',
   '  boolean_result (e := '+name+') (by decide) B ρ v (('+name+'_same B ρ).trans h)');
 }
 const entry='program'+(models.length-1);
 if(example)lines.push('theorem sample : eval '+example.arrays+' '+example.env+' '+entry+' = some '+example.value+' :=',
  '  ('+entry+'_same '+example.arrays+' '+example.env+').trans (by decide)');
 const last='Raptor.Generated.'+(example?'sample':entry+'_vm_sound');
 lines.push('end Raptor.Generated','#print axioms '+last,'');
 const certificate=lines.join('\n');
 verify(certificate,last,output);
 return {ok:true,scope:'Raptor.Core evaluation for every matching input. Equality before and after VM optimization. The frontend, projection, VM implementation and native backends remain trusted.',
  sourceSha256:hash(raw),expandedSha256:digest,projectionSha256:manifest,certificateSha256:hash(certificate),
  functions:models.map(({body,optimized,...info},i)=>({...info,rewritten:body!==optimized,theorem:'Raptor.Generated.program'+i+'_vm_sound'})),
  nodes,optimizedNodes,...example?{sample:example.value.slice(1,-1)}:{},output};
}

function verify(certificate,last,output){
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-lean-'));
 try{
  fs.writeFileSync(path.join(dir,'Certificate.lean'),certificate,{flag:'wx'});
  const child=cp.spawnSync(process.env.RAPTOR_LEAN||'lean',['-DwarningAsError=true','Certificate.lean'],
   {cwd:dir,encoding:'utf8',timeout:120000,maxBuffer:1024*1024});
  if(child.error)throw Error('Lean did not finish. Check RAPTOR_LEAN or PATH. '+child.error.message);
  if(child.status!==0||!child.stdout.includes(last)||child.stdout.includes('sorryAx'))
   throw Error('Lean did not verify the certificate.\n'+(child.stdout+child.stderr).slice(0,2500));
  if(output!==undefined)fs.writeFileSync(output,certificate,{flag:'wx'});
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}

module.exports={project,theory,strategy,verify};
if(require.main===module){
 try{
  const {values,positionals}=require('node:util').parseArgs({allowPositionals:true,
   options:{output:{type:'string'},args:{type:'string'}}});
  if(positionals.length!==1)throw Error('Expected one source file.');
  console.log(JSON.stringify(prove(positionals[0],values),null,2));
 }catch(e){
  console.error((e.code||'ProofRejected')+(e.line?' at line '+e.line:'')+' — '+e.message);
  process.exitCode=1;
 }
}
