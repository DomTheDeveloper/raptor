'use strict';
if(require.main===module)require('./plugins.js').commandLine();
// Compare the final functions by position. Only constructor terms, generated
// identifiers and digests reach Lean. No test can produce "equivalent".
const fs=require('node:fs'),crypto=require('node:crypto');
const R=require('./engine'),VM=require('./vm'),proof=require('./soundness');
const hash=s=>crypto.createHash('sha256').update(s).digest('hex');
function load(file){
 if(fs.statSync(file).size>65536)throw Error('Comparison source exceeds 64 KiB.');
 const source=require('./bring')(fs.readFileSync(file,'utf8'),file);
 if(source.length>65536)throw Error('Expanded source exceeds the comparison budget.');
 const admitted=R.certify(source,{scalar:true});
 if(!admitted.ok)throw admitted;
 const program=R.compile(source,{machine:false});
 const plain=p=>p.type==='int'&&p.declaration==='int'&&!p.domain&&!p.nonzero&&
  p.floor==null&&p.ceiling==null&&!p.num&&!p.wraps&&!p.bool;
 for(const f of program){
  if(!plain(f.returns)||!f.params.every(plain)||f.requires.length||f.assertions.length||
     f.when||f.pacts?.length||f.effectContract?.allowed.length||f.effectContract?.inferred.length||f.params.length>8)
   throw Error('Expected plain int functions with at most eight inputs and no contracts.');
 }
 const f=program.at(-1),names=f.params.map(p=>p.name);
 const {models}=R.proofTerm(source),model=models.at(-1);
 if(model.name!==f.name||model.bounds.length||model.buffers.length||model.boolean||
    model.nz.some(Boolean)||model.scalars.length!==names.length||
    model.scalars.some((p,i)=>p!==i)||new Set(names).size!==names.length)
  throw Error('Entry point does not match the projected integer slots.');
 return {program,model,info:{entry:f.name,parameters:names,expandedSha256:hash(source)}};
}
function certificate(a,b){
 const vars=a.model.scalars.map(i=>'x'+i),env='['+vars.join(',')+']';
 const context='['+vars.map(()=>false).join(',')+']';
 const binders=vars.length?'('+vars.join(' ')+' : Int)':'';
 const strategies=[a,b].map(p=>proof.strategy(p.model));
 const run='eval [] '+env+' ';
 const solve=(x,y)=>'by first | rfl | simp ['+x+','+y+',eval,Op.run,Test.run,Int.mul_comm,Int.add_comm,Int.add_assoc,Int.mul_assoc,Int.add_left_comm,Int.mul_left_comm,Int.mul_add,Int.add_mul] <;> omega';
 const same=[];
 const code=[proof.theory(strategies.some(s=>s.squares)),
  'namespace Raptor.Compare','open Raptor.Core','set_option maxRecDepth 4096',
  'set_option maxHeartbeats 1000000'];
 for(const [i,p] of [a,b].entries()){
  const id=i?'right':'left';
  code.push('-- Expanded source SHA-256 '+p.info.expandedSha256,
   'def '+id+' : Term := '+p.model.body,
   'def '+id+'VM : Term := '+p.model.optimized);
  if(strategies[i].squares){
   code.push('theorem '+id+'Same (B : Buffers) (ρ : Env) : eval B ρ '+id+' = eval B ρ '+id+'VM := '+strategies[i].proof);
   same.push('  have '+id+'Eq := '+id+'Same [] '+env);
  }else same.push('  have '+id+'Eq : '+run+id+' = '+run+id+'VM := '+solve(id,id+'VM'));
 }
 // A common successful result is stronger than equality of two partial
 // computations. Explicit tuples avoid vacuous environment assumptions.
 code.push('theorem equivalent '+binders+' : ∃ v, '+
   ['left','leftVM','right','rightVM'].map(t=>run+t+' = some v').join(' ∧ ')+' := by',
  '  have env : Matches '+context+' '+env+' := by',
  ...vars.map(()=>'    apply Matches.pushInt'),
  '    intro i b h','    simp at h',
  '  have buf : Covers [] [] := by intro i b h; simp at h',
  '  obtain ⟨v,h,_⟩ := sound (e := left) (by decide) [] '+env+' env buf',
  ...same,
  '  have same : '+run+'leftVM = '+run+'rightVM := '+solve('leftVM','rightVM'),
  '  have l := leftEq.symm.trans h',
  '  have r := same.symm.trans l',
  '  exact ⟨v,h,l,rightEq.trans r,r⟩',
  'end Raptor.Compare','#print axioms Raptor.Compare.equivalent','');
 return code.join('\n');
}
function compare(left,right,{output}={}){
 const a=load(left),b=load(right);
 const n=a.info.parameters.length;
 const details={left:a.info,right:b.info,checked:0};
 if(n!==b.info.parameters.length)throw Error('Different numbers of integer parameters.');
 // Include single-coordinate changes even when the product is too large.
 const seeds=new Set([0n,1n,-1n,2n,-2n,3n,-3n,7n,-7n]);
 // Probe literal thresholds and their neighbors, including inlined helpers.
 for(const p of [a,b])for(const [,s] of p.model.body.matchAll(/\(\.lit \((-?\d{1,6})\)\)/g)){
  if(seeds.size>=30)break;
  const v=BigInt(s);
  seeds.add(v).add(v-1n).add(v+1n);
 }
 const values=[...seeds];
 const inputs=new Set([Array(n).fill(0n).join(',')]);
 for(let i=0;i<n;i++)for(const v of values)
  inputs.add(Array.from({length:n},(_,j)=>i===j?v:0n).join(','));
 for(let i=0;i<Math.min(values.length**n,256);i++)
  inputs.add(Array.from({length:n},(_,j)=>values[Math.floor(i/values.length**j)%values.length]).join(','));
 let remaining=50000;
 const trip=()=>--remaining<0;
 for(const tuple of inputs){
  const args=tuple?tuple.split(',').map(BigInt):[];
  const [x,y]=[a,b].map(p=>VM.execute(p.program,args,{meter:{},arithmeticLimit:4096n,trip}));
  if(!x.ok||!y.ok)break;
  details.checked++;
  if(x.value!==y.value)return {...details,status:'different',args:args.map(String),
   leftValue:String(x.value),rightValue:String(y.value),scope:'Concrete checked VM results, arguments by position.'};
 }
 try{
  const text=certificate(a,b),theorem='Raptor.Compare.equivalent';
  proof.verify(text,theorem,output);
  return {...details,status:'equivalent',theorem,certificateSha256:hash(text),output,
   scope:'Lean proved a common result for all integer tuples by position in both source and optimized Raptor.Core projections. The frontend, projection and execution backends remain trusted.'};
 }catch(e){
  return {...details,status:'unknown',reason:e.message.split('\n')[0]};
 }
}
module.exports=compare;
if(require.main===module){
 let result;
 try{
  const {values,positionals}=require('node:util').parseArgs({allowPositionals:true,options:{output:{type:'string'}}});
  if(positionals.length!==2)throw Error('Expected two source files.');
  result=compare(...positionals,values);
 }catch(e){result={status:'unknown',reason:e.message}}
 console.log(JSON.stringify(result,null,2));
 process.exitCode={equivalent:0,different:1,unknown:2}[result.status];
}
