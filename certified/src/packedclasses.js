'use strict';
// Compress finite many-to-one classifiers. The VM enumerates every valid
// offset. Labels can be signed and need not be consecutive.
const freeze=require('./freeze');
module.exports=function packed(fn,env,line,lit){
  const p=fn.params[0];
  const bool=fn.declaration==='bool'&&fn.domain?.[0]===0n&&fn.domain[1]===1n;
  if(fn.params.length!==1||p.type!=='int'||!p.domain||p.nonzero||p.flow||
     p.floor!=null||p.low!=null||p.ceiling!=null||p.high!=null||(fn.domain&&!bool)||
     fn.nonzero||fn.resources||fn.risky||fn.probe||fn.pacts?.length)return false;
  const [lo,hi]=p.domain,span=hi-lo+1n;
  if(span<4n||span>4096n||lo< -(1n<<63n)||hi>=1n<<63n)return false;
  let comparisons=0;
  function visit(e){
    if(!e||typeof e!=='object')return;
    if(e.k==='binary'&&['==','!=','<','>','<=','>='].includes(e.op))comparisons++;
    for(const field of ['a','b','e','yes','no','body'])
      if(Array.isArray(e[field]))e[field].forEach(visit);else if(e[field])visit(e[field]);
  }
  fn.body.forEach(visit);
  if(comparisons<3)return false;
  // Boolean returns have already been lowered to integer 0/1 branches.
  const checked=freeze.evaluate(bool?{...fn,declaration:'int'}:fn,
    Array.from({length:Number(span)},(_,i)=>[lo+BigInt(i)]),200000);
  if(!checked)return false;
  if(bool&&checked.values.some(v=>v!==0n&&v!==1n))return false;
  const labels=[...new Set(checked.values)];
  if(labels.length>16||labels.length<2||labels.some(y=>BigInt.asIntN(64,y)!==y))return false;
  const bits=labels.length<=2?1:labels.length<=4?2:4,per=64/bits;
  const words=Array(Math.ceil(Number(span)/per)).fill(0n);
  checked.values.forEach((v,i)=>{
    words[Math.floor(i/per)]|=BigInt(labels.indexOf(v))<<BigInt(bits*(i%per));
  });
  line('static constexpr uint64_t matchWords[] = {'+words.map(v=>'0x'+v.toString(16)+'ULL').join(',')+'};');
  line('const uint64_t matchIndex = uint64_t('+env.get(p.name).id+') - uint64_t('+lit(lo)+');');
  line('const uint64_t matchClass = (matchWords[matchIndex / '+per+'] >> ((matchIndex % '+per+') * '+bits+')) & '+((1<<bits)-1)+';');
  if(labels.length===2)line('const int64_t foldResult = matchClass ? '+lit(labels[1])+' : '+lit(labels[0])+';');
  else{
    line('static constexpr int64_t matchLabels[] = {'+labels.map(lit).join(',')+'};');
    line('const int64_t foldResult = matchLabels[matchClass];');
  }
  return true;
};
