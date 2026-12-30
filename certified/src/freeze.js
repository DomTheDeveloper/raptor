'use strict';
// The checked VM supplies exact semantics. Decline effects, calls,
// dynamic collections, services and over-budget evaluations.
const VM=require('./vm');
const fits=x=>typeof x==='bigint' && -(1n<<4096n)<x && x<(1n<<4096n);
function eligible(f) {
  if(!f||f.service||f.unit||f.maybe||f.fields||f.deep||f.externalIO||f.num||
     f.mode!=='finite'||f.resources?.groups||f.declaration!=='int'||f.requires.length||
     f.when||f.assertions.length||f.failures?.length||f.params.some(p=>p.type!=='int'||p.num||p.changed))return false;
  let nodes=0;
  function expr(e) {
    if(++nodes>256||!e||e.flow||e.num||e.wraps||e.within||e.check)return false;
    if(e.k==='num')return fits(e.v);
    return e.k==='name'||(['binary','logic'].includes(e.k)&&expr(e.a)&&expr(e.b));
  }
  function block(xs) {
    return xs.every(s=>{
      if(++nodes>256||s.act||s.from||s.rc||s.counts)return false;
      if(s.k==='for')return block(s.body);
      if(!expr(s.e))return false;
      if(s.k==='if')return block(s.yes)&&block(s.no);
      if(s.k==='while')return block(s.body);
      return ['let','var','set','return'].includes(s.k);
    });
  }
  return block(f.body);
}
function evaluate(f,inputs,steps) {
  if(!eligible(f))return null;
  // VM.execute restarts the meter for every invocation.
  const meter={},values=[];
  let spent=0;
  const opts={meter,trip:()=>spent+meter.steps>steps,saw(s,v){
    if(!fits(v)||spent+meter.steps>steps)throw new RangeError();
  }};
  for(const args of inputs){
    meter.begun=false;
    const r=VM.execute([f],args,opts);
    if(!r.ok||!fits(r.value)||spent+meter.steps>steps)return null;
    spent+=meter.steps;
    values.push(r.value);
  }
  return {values,steps:spent};
}
function closed(fs) {
  if(fs.length!==1||fs[0].params.length)return null;
  const r=evaluate(fs[0],[[]],300000);
  return r&&{value:String(r.values[0]),steps:r.steps};
}
// Every input read must be x % d for a divisor d of m. Pick an admitted representative
// of each equivalence class. Limit the table to 16 KiB.
function residue(fn,env,line,columns=false){
  if(!fn.params.length||!eligible(fn)||fn.params.some(p=>!p.domain||p.nonzero||
     p.floor!=null||p.ceiling!=null||p.low!=null||p.high!=null))return false;
  const names=new Set(fn.params.map(p=>p.name));
  const periods=new Map();
  let work=0;
  function expr(e){
    if(e.k==='name')return !names.has(e.name);
    if(e.k==='num')return true;
    if(e.op==='%'&&e.a.k==='name'&&names.has(e.a.name)&&e.b.k==='num'){
      const key=e.a.name;
      let m=periods.get(key)||1n;
      const d=e.b.v;
      if(d<=0n||d>16384n)return false;
      let a=m,b=d;
      while(b)[a,b]=[b,a%b];
      m=m/a*d;
      periods.set(key,m);
      work++;
      return m<=16384n;
    }
    if(e.op==='/'||e.op==='%')work++;
    return expr(e.a)&&expr(e.b);
  }
  function body(b){
    return b.every(s=>{
      if(s.name&&names.has(s.name))return false;
      if(s.body)work+=4;
      return (!s.e||expr(s.e))&&(!s.body||body(s.body))&&(!s.yes||body(s.yes)&&body(s.no));
    });
  }
  if(!body(fn.body)||!periods.size||work<3)return false;
  let size=1n;
  const axes=[];
  for(const [key,m] of periods){
    const v=env.get(key);
    size*=m;
    if(size>16384n||!v||v.lo<0n||v.hi>4294967295n||v.hi-v.lo+1n<m)return false;
    axes.push({m,v,ix:fn.params.findIndex(p=>p.name===key)});
  }
  if(size<2n)return false;
  const inputs=Array.from({length:Number(size)},(_,i)=>{
    let index=BigInt(i);
    const row=fn.params.map(p=>p.domain[0]);
    for(const {m,v,ix} of axes){
      row[ix]=v.lo+(m+index%m-v.lo%m)%m;
      index/=m;
    }
    return row;
  });
  const result=evaluate(fn,inputs,6000000);
  if(!result)return false;
  const ys=result.values;
  if(columns&&axes.length===1&&require('./columnfold')(axes[0].v,axes[0].m,ys,line))return true;
  let index='';
  for(const {m,v} of axes.reverse()){
    const digit='uint32_t('+v.id+') % '+m+'u';
    index=index?'('+index+') * '+m+'u + '+digit:digit;
  }
  if(ys.every(x=>0n<=x&&x<=255n)){
    line('static constexpr uint8_t residueValues[] = {'+ys.join(',')+'};');
    line('const int64_t foldResult = residueValues['+index+'];');
    return true;
  }
  // Predict a linear trend and store only the exact signed residuals.
  // Reject the model unless every cell and intermediate fits its native type.
  if(ys.some(x=>x<0n||x>4294967295n)||ys.at(-1)<ys[0])return false;
  if(axes.length===1&&scaledResidue(axes[0],ys,line))return true;
  for(let shift=16n;shift>=0n;shift--){
    const slope=(((ys.at(-1)-ys[0])<<shift)+(size-1n)/2n)/(size-1n);
    if(slope*(size-1n)>4294967295n)continue;
    const delta=ys.map((y,i)=>y-ys[0]-((BigInt(i)*slope)>>shift));
    if(delta.some(d=>d< -128n||d>127n))continue;
    line('static constexpr int8_t residueDelta[] = {'+delta.join(',')+'};');
    line('const uint32_t phaseIndex = '+index+';');
    line('const int64_t foldResult = INT64_C('+ys[0]+') + ((phaseIndex * '+slope+
         'u) >> '+shift+') + residueDelta[phaseIndex];');
    return true;
  }
  return false;
}
// The high bits of the wrapped product give floor((x % m)*n/m).
// Multiplying by ceil(2^64/m) can only increase this scaled fraction.
// Bound that increase below 1/m, the minimum gap to the next integer.
function scaledResidue({m,v},ys,line){
  const bits=BigInt((m-1n).toString(2).length),n=1n<<bits;
  if(n<=m||n>16384n)return false;
  const W=1n<<64n,c=(W+m-1n)/m;
  if(v.hi*(c*m-W)*n>=W)return false;
  const slope=(ys.at(-1)-ys[0])*m*256n/((m-1n)*n);
  if(slope<=0n||slope*(n-1n)>4294967295n)return false;
  // n > m makes the mapping injective. Unused slots are unreachable.
  const delta=Array(Number(n)).fill(0n);
  for(let i=0n;i<m;i++){
    const slot=i*n/m,d=ys[i]-ys[0]-((slot*slope)>>8n);
    if(d<0n||d>255n)return false;
    delta[slot]=d;
  }
  line('static constexpr uint8_t residueDelta[] = {'+delta.join(',')+'};');
  line('const uint32_t phaseIndex = (uint64_t('+v.id+') * '+c+'ULL) >> '+(64n-bits)+';');
  line('const int64_t foldResult = INT64_C('+ys[0]+') + ((phaseIndex * '+slope+'u) >> 8) + residueDelta[phaseIndex];');
  return true;
}
module.exports={closed,evaluate,residue};
