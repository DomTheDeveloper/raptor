'use strict';
// Lean source is assembled solely from the planner's arithmetic grammar,
// internal numbered identifiers, and decimal integers. No source interpolation.
const fs=require('node:fs'),path=require('node:path');
const R=require('./engine.js');
const signed=x=>String(x).startsWith('-')?'('+x+')':String(x);
function rangeProof(r,i) {
  const facts=[], names=[];
  for(const x of r.inputs){
    if(x.lo!=null) facts.push(signed(x.lo)+' ≤ '+x.id);
    if(x.hi!=null) facts.push(x.id+' ≤ '+signed(x.hi));
    names.push(x.id);
  }
  const exists=names.length?'∃ '+names.join(' ')+' : Int, ':'';
  const props=[...facts,'Visits '+r.start+' '+r.stop+' '+signed(r.step)+' k'];
  const cases=[...names,...facts.map((_,j)=>'h'+j),'v'];
  const lines=['def witness'+i+' (k : Nat) : Prop := '+exists+props.join(' ∧ '),
    'theorem trips'+i+' {k : Nat} (h : witness'+i+' k) : k ≤ '+r.trips+' := by',
    '  unfold witness'+i+' at h'];
  if(cases.length>1)lines.push('  obtain ⟨'+cases.join(', ')+'⟩ := h');
  else lines.push('  have v := h');
  for(const [j,[x,y,a,b,c,d,l,u]] of r.products.entries()){
    const args=[['x',x],['y',y],['a',a],['b',b],['c',c],['d',d],['l',l],['u',u]];
    lines.push('  have product'+j+' := corners '+args.map(([k,n])=>'('+k+' := '+signed(n)+')').join(' '),
      '    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)');
  }
  lines.push('  apply count v','  intro j hj','  split at hj <;> omega');
  return lines.join('\n');
}
function storageProof(p,i) {
  const ids=new Set();
  function build(x) {
    if (x.op==='zero')return ['(.loop 0 .push)','(Nat.le_refl 0)'];
    if (!x.a)return ['.'+x.op,'(Nat.le_refl '+x.cost+')'];
    const [a,ha]=build(x.a);
    if (x.op==='loop') {
      const dynamic=x.id!==undefined;
      if(dynamic)ids.add(x.id);
      const k=dynamic?'k'+x.id:x.count;
      const h=dynamic?'(trips'+x.id+' v'+x.id+')':'(Nat.le_refl '+x.count+')';
      return ['(.loop '+k+' '+a+')','(Nat.mul_le_mul '+h+' '+ha+')'];
    }
    const [b,hb]=build(x.b);
    const h=x.op==='seq'?'Nat.add_le_add '+ha+' '+hb:
      'Nat.max_le.mpr ⟨Nat.le_trans '+ha+' (by decide), Nat.le_trans '+hb+' (by decide)⟩';
    return ['(.'+x.op+' '+a+' '+b+')','(show budget (.'+x.op+' '+a+' '+b+') ≤ '+x.cost+' from '+h+')'];
  }
  const {initial,cmd}=p.growth,[code,proof]=build(cmd);
  const args=[...ids].map(j=>'(k'+j+' : Nat) (v'+j+' : witness'+j+' k'+j+')').join(' ');
  const prefix=p.growth.from?' (initial : Nat) (h : initial ≤ '+initial+')':'';
  const first=p.growth.from?'initial':initial;
  const initProof=p.growth.from?'h':'(Nat.le_refl '+initial+')';
  return ['theorem storage'+i+' '+args+prefix+' {last high : Nat}',
    '    (run : Run '+code+' '+first+' last high) : high ≤ '+p.capacity+' := by',
    '  have b : budget '+code+' ≤ '+cmd.cost+' := '+proof,
    '  exact Nat.le_trans (run_bound run).2 (Nat.le_trans (Nat.add_le_add '+initProof+' b) (by decide))'].join('\n');
}
function certificate(src) {
  const fns=R.compile(src),parts=[],summary=[];
  for(const [i,f] of fns.entries()){
    const v=f.vectors;
    if(!v?.lists?.length)continue;
    const ranges=v.ranges||[], lists=v.lists;
    for(const p of lists)if(!p.growth)throw Error('No structured growth certificate for '+f.name+'.'+p.name+'.');
    parts.push('namespace Function'+i,...ranges.map(rangeProof),...lists.map(storageProof),'end Function'+i);
    summary.push({function:f.name,loops:ranges.map(r=>({line:r.line,start:r.start,stop:r.stop,step:r.step,trips:r.trips,inputs:r.inputs})),
      lists:lists.map(p=>({name:p.name,slots:p.capacity,initialBound:p.growth.initial,copyOf:p.growth.from}))});
  }
  if(!summary.length)throw Error('No supported growing lists in this program.');
  const lib=name=>fs.readFileSync(path.resolve(__dirname,'../../proofs/perceus',name+'.lean'),'utf8');
  return {summary,source:[lib('Perceus'),lib('RangeBounds').replace(/^import Init\s*/,''),
    'open Raptor.Growth Raptor.RangeBounds','set_option linter.unusedVariables false',
    ...parts,''].join('\n\n')};
}
module.exports={certificate};
if(require.main===module)try{
  const file=process.argv[2];
  const {source,summary}=certificate(fs.readFileSync(file==='-'?0:file,'utf8'));
  if(process.argv.includes('--emit'))process.stdout.write(source);
  else {
    const tmp=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'raptor-growth-'));
    try{
      const proof=path.join(tmp,'Growth.lean');
      fs.writeFileSync(proof,source);
      const p=require('node:child_process').spawnSync(process.env.LEAN||'lean',[proof],{encoding:'utf8'});
      if(p.error)throw p.error;
      if(p.status!==0)throw Error('Lean rejected the certificate.\n'+p.stdout+p.stderr);
      console.log(JSON.stringify({verified:true,scope:'range trips and projected list lengths',summary},null,2));
    }finally{fs.rmSync(tmp,{recursive:true,force:true});}
  }
}catch(e){console.error(e.message);process.exitCode=1}
