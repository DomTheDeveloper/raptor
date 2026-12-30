'use strict';
// Optional strict gate. A witness proves only that the input contract admits
// a tuple. Reuse the VM's boundary checks without running the function body.
const VM=require('./vm');

module.exports=function witness(fn,fail){
  const {params,name,line,requires}=fn;
  const refuse=(code,at,reason)=>fail(code,at,name+' — '+reason);
  if(fn.when||fn.pacts?.some(p=>p.pre)||params.some(p=>
      p.type!=='int'||p.flow||p.out||p.num||p.wraps||p.name.includes('.')))
    return refuse('WitnessUnsupported',line,'Expected plain integer inputs and unconditional contracts.');
  const used=new Set(),seeds=new Set([0n,1n,-1n,2n,-2n]);
  let nodes=1;
  function term(e){
    nodes++;
    if(e.k==='num'&&typeof e.v==='bigint'){seeds.add(e.v);return true}
    if(e.k==='name'&&params.some(p=>p.name===e.name)){used.add(e.name);return true}
    return e.k==='binary'&&['+','-','*'].includes(e.op)&&term(e.a)&&term(e.b);
  }
  for(const {e,line:at} of requires){
    if(e.k!=='binary'||!['==','!=','<','<=','>','>='].includes(e.op)||!term(e.a)||!term(e.b))
      return refuse('WitnessUnsupported',at,'Expected a comparison of integer expressions.');
  }
  const at=requires[0]?.line??line;
  const budget=Math.min(4096,Math.floor(250000/nodes));
  let count=1n;
  const ranges=params.map(p=>{
    const lo=p.floor??p.domain?.[0],hi=p.ceiling??p.domain?.[1];
    if(lo!==undefined)seeds.add(lo);
    if(hi!==undefined)seeds.add(hi);
    if(used.has(p.name)){
      if(lo===undefined||hi===undefined)count=BigInt(budget)+1n;
      else count*=hi-lo+1n;
    }
    return {p,lo,hi};
  });
  // One value suffices for each independent, nonempty interval. Enumerate
  // all coupled inputs only if the full Cartesian product fits the budget.
  const exhaustive=count<=BigInt(budget);
  const choices=ranges.map(({p,lo,hi})=>{
    const accepts=v=>v!==undefined&&(!p.nonzero||v!==0n)&&
      (lo===undefined||lo<=v)&&(hi===undefined||v<=hi);
    const options=new Set([0n,1n,-1n,lo,hi].filter(accepts));
    if(!used.has(p.name))return [...options].slice(0,1);
    if(exhaustive){
      for(let v=lo;v<=hi;v++)if(accepts(v))options.add(v);
    }else{
      for(const v of seeds){
        for(const x of [v,v-1n,v+1n,-v])if(accepts(x))options.add(x);
        if(options.size>=32)break;
      }
    }
    return [...options];
  });
  const probe={params,name,line,requires,type:'int',body:[{k:'return',line,e:{k:'num',line,v:0n}}]};
  const args=[];
  let tried=0;
  function search(i){
    if(i<choices.length){
      for(const v of choices[i]){
        if(tried>=budget)break;
        args[i]=v;
        if(search(i+1))return true;
      }
      return false;
    }
    tried++;
    const r=VM.execute([probe],args,{meter:{},arithmeticLimit:32768n});
    if(!r.ok&&r.code!=='Invalid')
      refuse('WitnessUnknown',r.line,'The VM could not evaluate the input contract ('+r.code+').');
    return r.ok;
  }
  if(search(0))return Object.fromEntries(params.map((p,i)=>[p.name,String(args[i])]));
  if(exhaustive)return refuse('EmptyDomain',at,'No input satisfies all requirements.');
  return refuse('WitnessUnknown',at,'No witness found after '+tried+' candidates. The domain may still be nonempty.');
};
