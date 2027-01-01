'use strict';
// Compile a deterministic weighted graph. Oversized tables or unsafe
// intermediates leave the existing runtime cycle detector available.
const discover=require('./orbitplan');
const MAX=(1n<<63n)-1n, SCALE=1n<<64n, abs=x=>x<0n?-x:x;
function storage(xs){
  const signed=xs.some(v=>v<0);
  for(const bits of [8,16,32,64]){
    const end=1n<<BigInt(bits-Number(signed));
    if(xs.every(v=>-end<=v&&v<end))
      return {type:(signed?'':'u')+'int'+bits+'_t',size:bits/8};
  }
  throw Error('Orbit table width exceeds 64 bits');
}
// At the refinement fixed point every class emits a single weight and
// transitions to a single class. Abandon merging if the budget expires.
function minimize(next,w){
  let ids=next.map(()=>0),size=1;
  for(let k=0;k<32;k++){
    const classes=new Map();
    const updated=next.map((s,i)=>{
      const key=w[i]+'/'+ids[s];
      if(!classes.has(key))classes.set(key,classes.size);
      return classes.get(key);
    });
    if(classes.size===size){
      const reps=[];
      updated.forEach((v,i)=>{reps[v]??=i});
      return {index:updated,next:reps.map(i=>updated[next[i]]),w:reps.map(i=>w[i])};
    }
    ids=updated;size=classes.size;
    if(size===next.length)break;
  }
  return {index:next.map((_,i)=>i),next,w};
}
function layout(spec){
  const limit=BigInt(spec.limit),weights=spec.weight.map(BigInt),state=spec.result==='state';
  if(weights.some(x=>abs(x)>MAX))return null;
  const {next,w,index}=minimize(spec.next,weights);
  const base=state?BigInt(index.length-1):0n;
  const descriptors=[],early=[],cycles=[],periods=[],visits=new Int32Array(next.length).fill(-1);
  const done=new Array(next.length);
  let maxDepth=0;
  for(let i=0;i<next.length;i++){
    if(done[i])continue;
    const path=[];
    let s=i;
    while(!done[s]&&visits[s]<0){
      visits[s]=path.length;path.push(s);s=next[s];
    }
    if(!done[s]){
      const nodes=path.splice(visits[s]),p=nodes.length,id=periods.length;
      const start=cycles.length;
      let sum=0n,peak=0n;
      cycles.push(0n);
      for(const j of nodes.concat(nodes)){
        sum+=w[j];cycles.push(sum);
        if(abs(sum)>peak)peak=abs(sum);
      }
      if(peak>MAX)return null;
      periods.push({start,inv:p===1?0n:(SCALE+BigInt(p)-1n)/BigInt(p),sum:cycles[start+p],p,peak});
      for(let j=0;j<p;j++)done[nodes[j]]={id,phase:start+j,depth:0};
    }
    for(const j of path.reverse()){
      const d=done[next[j]];
      done[j]={id:d.id,phase:d.phase,depth:d.depth+1};
      maxDepth=Math.max(maxDepth,d.depth+1);
    }
  }
  for(let i=0;i<next.length;i++){
    const {id,phase,depth}=done[i],{p,sum,peak}=periods[id];
    if(early.length+depth>131072)return null;
    const offset=early.length;
    let t=0n,s=i;
    for(let j=0;j<depth;j++){
      if(abs(t)+base>MAX)return null;
      early.push(t);t+=w[s];s=next[s];
    }
    const bias=t-cycles[phase];
    if(abs(bias)+limit/BigInt(p)*abs(sum)+peak+base>MAX)return null;
    descriptors.push({offset,bias,depth,phase,p,id});
  }
  const rows=index.map(i=>descriptors[i]);
  const fields=['bias','offset','depth','phase','p','id'].map(key=>
    ({key,...storage(rows.map(row=>row[key]))})).sort((a,b)=>b.size-a.size);
  const align=fields[0].size;
  const stride=Math.ceil(fields.reduce((n,f)=>n+f.size,0)/align)*align;
  const tables={cycles,first:state?spec.next:weights};
  if(early.length)tables.early=early;
  const bytes=rows.length*stride+periods.length*16+
    Object.values(tables).reduce((n,xs)=>n+storage(xs).size*xs.length,0);
  if(bytes>262144)return null;
  const reciprocal=periods.every(t=>limit*BigInt(t.p)<SCALE);
  const info={kind:'orbit-fold',instruction:state?'STATE.ADVANCE':'ORBIT.SUM',
    count:spec.count,seed:spec.seed,limit:spec.limit,states:rows.length,classes:next.length,
    maxDepth,periods:periods.map(t=>t.p),bytes,reciprocal,recursive:!!spec.recursive,helpers:spec.helpers||[]};
  return {info,rows,periods,fields,tables};
}
// Equalize the tail length when the count-major short table fits. The long
// path needs no depth lookup. Keep every arithmetic operand in one row.
function commonDepth(spec,compact){
  const d=compact.info.maxDepth,m=spec.next.length,limit=BigInt(spec.limit);
  if(!d||d>64||BigInt(d)>=limit||d*m>65536)return null;
  const state=spec.result==='state',extra=state?BigInt(m-1):0n;
  const {index,next,w}=minimize(spec.next,spec.weight.map(BigInt));
  const values=next.map(()=>0n),at=next.map((_,i)=>i),early=[];
  for(let j=0;j<d;j++){
    for(const k of index)early.push(values[k]);
    for(let i=0;i<next.length;i++){
      values[i]+=w[at[i]];
      if(abs(values[i])+extra>MAX)return null;
      at[i]=next[at[i]];
    }
  }
  const {cycles}=compact.tables,rows=[];
  const inv=compact.info.reciprocal&&compact.periods.length>1;
  for(const [i,k] of index.entries()){
    const r=compact.rows[i],{p,sum,peak,inv:factor,start}=compact.periods[r.id];
    const phase=start+(r.phase-start+d-r.depth)%p,bias=values[k]-cycles[phase];
    if(abs(bias)+limit/BigInt(p)*abs(sum)+peak+extra>MAX)return null;
    rows.push({bias,p,phase,sum,...(inv?{inv:factor}:{})});
  }
  const fields=Object.keys(rows[0]).map(key=>({key,...storage(rows.map(row=>row[key]))}))
    .sort((a,b)=>b.size-a.size);
  const alignment=fields[0].size;
  const stride=Math.ceil(fields.reduce((n,f)=>n+f.size,0)/alignment)*alignment;
  const bytes=m*stride+storage(early).size*early.length+storage(cycles).size*cycles.length;
  if(bytes>98304)return null;
  return {info:{...compact.info,layout:'common-depth',compactBytes:compact.info.bytes,bytes},
    fields,rows,periods:compact.periods,tables:{cycles,early}};
}
// Split a single wide multiplication. The high half supplies the quotient.
// The top b bits of the low half index a pre-permuted phase table. If
// x*p*2^b < 2^64, rounding the reciprocal adds strictly less than 1/p
// to the scaled fraction. It cannot change floor((x mod p)*2^b/p).
function phaseTable(spec,common){
  const {periods,rows,info}=common;
  if(periods.length<2||!info.reciprocal||periods.some(t=>t.p===1))return null;
  const pmax=Math.max(...periods.map(t=>t.p)),bits=Math.ceil(Math.log2(pmax)),size=2**bits;
  if(size>256||BigInt(spec.limit)*BigInt(pmax*size)>=SCALE)return null;
  const offsets=new Map(),cycles=[],remapped=[];
  for(const {bias,phase,p,sum,inv} of rows){
    if(!offsets.has(phase)){
      if(cycles.length+size>16384)return null;
      const base=cycles.length;
      offsets.set(phase,base);
      cycles.push(...Array(size).fill(0n));
      for(let r=0;r<p;r++)cycles[base+Math.floor(r*size/p)]=common.tables.cycles[phase+r];
    }
    remapped.push({inv,bias,sum,phase:offsets.get(phase)});
  }
  const fields=['inv','bias','sum','phase'].map(key=>({key,...storage(remapped.map(r=>r[key]))}))
    .sort((a,b)=>b.size-a.size);
  const stride=Math.ceil(fields.reduce((n,f)=>n+f.size,0)/8)*8;
  const early=common.tables.early;
  const bytes=stride*rows.length+storage(cycles).size*cycles.length+storage(early).size*early.length;
  if(bytes>131072)return null;
  return {rows:remapped,fields,periods,tables:{cycles,early},
    info:{...info,bytes,layout:'split-product',phaseBits:bits}};
}
function emit(plan,n,seed,line,variant){
  const {info,rows,periods,fields,tables}=plan;
  const state=info.instruction==='STATE.ADVANCE';
  line('// Raptor '+info.instruction+' on '+info.states+' input states, '+info.classes+' equivalence classes.');
  const array=(type,name,items)=>{
    line('static constexpr '+type+' '+name+'[] = {');
    for(let i=0;i<items.length;i+=16)line('  '+items.slice(i,i+16).join(',')+',');
    line('};');
  };
  // Avoid unsigned promotion when multiplying a wide positive sum by
  // a quotient before applying a negative prefix correction.
  const member=f=>(f.key==='sum'&&f.type==='uint64_t'?'int64_t':f.type)+' '+f.key+';';
  line('struct OrbitRow { '+fields.map(member).join(' ')+' };');
  const common=info.layout==='common-depth'||info.layout==='split-product';
  if(!common)line('struct OrbitPeriod { uint64_t inv; int64_t sum; };');
  array('OrbitRow','orbitRows',rows.map(r=>'{'+fields.map(f=>r[f.key]+(f.key==='inv'?'ULL':'')).join(',')+'}'));
  if(!common)array('OrbitPeriod','orbitPeriods',periods.map(t=>'{'+t.inv+'ULL,'+t.sum+'LL}'));
  for(const [name,items] of Object.entries(tables))
    if(name!=='first'||variant!=='uniform')array(storage(items).type,'orbit_'+name,items);
  line('int64_t foldResult;');
  if(common){
    line('if ('+n+' < '+info.maxDepth+') {');
    line('  foldResult = int64_t(orbit_early['+n+' * '+rows.length+' + '+seed+'])'+(state?' + '+seed:'')+';');
    line('} else {');
    line('  const auto row = orbitRows['+seed+'];');
    line('  const uint64_t steps = uint64_t('+n+') - '+info.maxDepth+';');
    line('  const auto& period = row;');
  }else{
    line(variant==='uniform'?'{':'if ('+n+' == 1) { foldResult = orbit_first['+seed+']; } else {');
    line('  const auto row = orbitRows['+seed+'];');
    if(tables.early)line('  if ('+n+' < row.depth) { foldResult = int64_t(orbit_early[row.offset + '+n+'])'+(state?' + '+seed:'')+'; } else {');
    line('  const uint64_t steps = uint64_t('+n+') - row.depth;');
    line('  const auto period = orbitPeriods[row.id];');
  }
  const mul='uint64_t((__uint128_t(steps) * period.inv) >> 64)';
  const q=periods.length===1?'steps / '+periods[0].p+'ULL':
    variant==='division'||!info.reciprocal?'steps / row.p':periods.some(t=>t.p===1)?'row.p == 1 ? steps : '+mul:mul;
  if(info.phaseBits){
    line('  const __uint128_t product = __uint128_t(steps) * period.inv;');
    line('  const int64_t quotient = int64_t(product >> 64);');
    line('  const uint64_t residue = uint64_t(product) >> '+(64-info.phaseBits)+';');
  }else{
    line('  const int64_t quotient = int64_t('+q+');');
    line('  const uint64_t residue = steps - uint64_t(quotient) * row.p;');
  }
  line('  foldResult = int64_t(row.bias) + quotient * period.sum + int64_t(orbit_cycles[row.phase + residue])'+(state?' + '+seed:'')+';');
  if(!common&&tables.early)line('  }');
  line('}');
}
function compile(functions,name,probe,info,variant='default'){
  if(!/^raptor_[A-Za-z0-9_]{1,32}$/.test(name)||!functions.length)return '';
  const fn=functions.at(-1);
  if(fn.params.length!==2)return '';
  const spec=discover(fn,functions);
  if(!spec)return '';
  const compact=layout(spec);
  if(!compact)return '';
  const common=variant==='default'||variant==='common'?commonDepth(spec,compact):null;
  const p=common?(variant==='default'&&phaseTable(spec,common)||common):compact;
  const args=fn.params.map(v=>v.name===spec.count?'n':'seed');
  const out=['#include <stdint.h>','static inline bool '+name+'_try(int64_t '+args.join(', int64_t ')+', int64_t *out) {'];
  for(const check of ['!out','uint64_t(n) > '+spec.limit+'ULL','uint64_t(seed) >= '+spec.next.length+'ULL'])
    out.push('    if (__builtin_expect('+check+', 0)) return false;');
  emit(p,'n','seed',s=>out.push('    '+s),variant);
  out.push('    *out = foldResult; return true;','}');
  if(info)Object.assign(info,p.info);
  if(probe)probe.complete=true;
  return out.join('\n')+'\n';
}
module.exports={compile,layout,minimize,commonDepth};
