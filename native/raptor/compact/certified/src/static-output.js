'use strict';
// Compile checked scalar programs with deterministic output. Capture writes
// in memory, never invoke a source subprocess or observe external inputs.
const VM=require('./vm');
const MAX_BYTES=65536,MAX_STEPS=300000;
const fits=x=>typeof x==='bigint' && -(1n<<4096n)<x && x<(1n<<4096n);
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.check&&!x.act&&!x.rc;
const ops=new Set(['+','-','*','/','%','<','<=','==','!=','>=','>','and','or']);
const digest=b=>require('node:crypto').createHash('sha256').update(b).digest('hex');
function eligible(fs){
  const helpers=new Set(['min','max']);
  let nodes=0,prints=0,arrays=0;
  function expr(e){
    if(++nodes>256||!plain(e))return false;
    if(e.k==='index')return !e.top&&expr(e.index);
    if(e.k==='call')return helpers.has(e.name)&&e.args.every(expr);
    if(e.k==='num')return fits(e.v);
    return e.k==='name'||((e.k==='binary'||e.k==='logic')&&ops.has(e.op)&&expr(e.a)&&expr(e.b));
  }
  function block(xs){
    return xs.every(s=>{
      if(++nodes>256||!plain(s)||(s.counts&&!(s.k==='var'&&s.type==='int')))return false;
      if(s.k==='print'){
        ++prints;
        if(s.e)return expr(s.e);
        return typeof s.text==='string'&&s.text.length<=MAX_BYTES&&
          !s.text.includes('\0')&&Buffer.from(s.text).toString()===s.text;
      }
      if(s.k==='array'){
        ++arrays;
        return !s.blank&&Number.isSafeInteger(s.exact)&&s.exact>=0&&s.exact<=4096&&expr(s.e);
      }
      if(s.k==='put')return !s.at?.top&&expr(s.index)&&expr(s.e);
      if(s.k==='for'&&s.from)return block(s.body);
      if(s.k==='for')return fits(s.start)&&Number.isSafeInteger(s.count)&&
        s.count>=0&&s.count<=MAX_STEPS&&block(s.body);
      if(!expr(s.e))return false;
      if(s.k==='if')return block(s.yes)&&block(s.no);
      if(s.k==='while')return block(s.body);
      return ['let','var','set','return'].includes(s.k);
    });
  }
  for(const f of fs){
    if(f?.deep&&f.deepest&&!f.unit)helpers.add(f.name);
    if(!f||f.mode!=='finite'||f.service||f.maybe||f.fields||(f.deep&&!f.deepest)||f.externalIO||
       f.resources||f.when||f.requires.length||f.assertions.length||f.failures?.length||
       f.risky||f.num||(!f.unit&&f.declaration!=='int')||f.params.length>16||
       f.params.some(p=>!plain(p)||p.type!=='int'||p.changed)||!block(f.body))return false;
    // Caching a helper must not suppress output or observable mutation.
    if(f.deep&&prints)return false;
    if(f!==fs.at(-1)){
      if(f.unit||prints)return false;
      helpers.add(f.name);
    }
  }
  const main=fs.at(-1);
  const loop=main.params.length&&main.body.some(s=>s.k==='for'||s.k==='while');
  return prints>0||(!main.unit&&(fs.length>1||main.deep||arrays>0||loop));
}
function memoFor(budget){
  const cache=new Map();
  let bytes=0;
  budget.hits=0;
  return (fn,xs,compute)=>{
    if(!fn.deep||!xs.every(fits))return compute();
    const key=fn.id+':'+xs.join(',');
    if(cache.has(key)){budget.hits++;return cache.get(key)}
    const result=compute();
    const size=key.length+512;
    if(result.ok&&fits(result.value)&&cache.size<4096&&bytes+size<=2097152){
      cache.set(key,result);bytes+=size;
    }
    return result;
  };
}
function run(fs,args,budget){
  const meter={},chunks=[];
  let total=0,lines=0;
  function add(s){
    const bytes=Buffer.byteLength(s)+1;
    if(bytes>MAX_BYTES-total||bytes>budget.remaining)throw new RangeError();
    total+=bytes;budget.remaining-=bytes;chunks.push(s,'\n');lines++;
  }
  function check(){if(budget.steps+meter.steps>MAX_STEPS)throw new RangeError()}
  try{
    const r=VM.execute(fs,args,{meter,writeLine:add,trip:()=>budget.steps+meter.steps>MAX_STEPS,
      statement:check,arithmeticLimit:4096n,depth:512,memoCall:budget.memo??=memoFor(budget),
      saw(s,v){if(!fits(v))throw new RangeError();check()}});
    if(!r.ok||!fits(r.value)||!Number.isSafeInteger(meter.steps))return null;
    check();budget.steps+=meter.steps;
    if(!fs.at(-1).unit)add(String(r.value));
    const bytes=Buffer.from(chunks.join(''));
    return bytes.length===total?{bytes,lines,value:r.value}:null;
  }catch(e){if(e instanceof RangeError)return null;throw e}
}
function literal(bytes){
  return 'static constexpr char answer[] =\n'+bytes.toString('hex').match(/.{1,128}/g)
    .map(row=>'    "'+row.replace(/../g,b=>'\\x'+b)+'"').join('\n')+';';
}
const domain=p=>p.domain&&p.domain[0]>=0n&&p.domain[0]<=p.domain[1]&&p.domain[1]<(1n<<63n);
function capture(fs){
  const f=fs.at(-1);
  if(!f||!f.params.every(p=>domain(p)&&p.domain[0]===p.domain[1])||!eligible(fs))return null;
  const args=f.params.map(p=>p.domain[0]),budget={steps:0,remaining:MAX_BYTES};
  const r=run(fs,args,budget);
  if(!r||!r.bytes.length)return null;
  const frozen={kind:'stdout',steps:budget.steps,bytes:r.bytes.length,records:r.lines,
    arguments:args.map(String),sha256:digest(r.bytes)};
  if(budget.hits)frozen.memo_hits=budget.hits;
  return {frozen,data:literal(r.bytes),args};
}
// For full tables, check the whole declared rectangle. Partial tables
// only live in the general CLI, with the original fallback on every miss.
function family(fs,partial=false){
  const f=fs.at(-1);
  if(!f||!f.params.length||!eligible(fs))return null;
  let axes;
  if(partial){
    const [p]=f.params;
    if(!f.unit||f.params.length!==1||p.domain||p.nonzero||p.floor>0n||p.ceiling!=null)return null;
    axes=[[0n,128n]];
  }else{
    if(!f.params.every(domain))return null;
    axes=f.params.map(p=>p.domain);
  }
  const count=axes.reduce((n,[l,h])=>n*(h-l+1n),1n);
  if(count<2n||count>256n)return null;
  const budget={steps:0,remaining:MAX_BYTES*8},rows=[];
  for(let i=0n;i<count;i++){
    let index=i;
    const args=axes.map(([l,h])=>{
      const width=h-l+1n,v=l+index%width;
      index/=width;return v;
    });
    const r=run(fs,args,budget);
    if(!r)return null;
    rows.push(r.bytes);
  }
  // Store long rows first so shorter prefixes can reuse the same bytes.
  const store=Buffer.alloc(MAX_BYTES),offsets=[],lengths=[];
  let end=0;
  for(const i of rows.map((_,i)=>i).sort((a,b)=>rows[b].length-rows[a].length)){
    const row=rows[i];
    let start=store.subarray(0,end).indexOf(row);
    if(start<0){
      if(end+row.length>MAX_BYTES)return null;
      start=end;end+=row.length;row.copy(store,start);
    }
    offsets[i]=start;lengths[i]=row.length;
  }
  if(!end)return null;
  const payload=store.subarray(0,end);
  if(!rows.every((row,i)=>row.equals(payload.subarray(offsets[i],offsets[i]+lengths[i]))))return null;
  const array=(name,a)=>'static constexpr uint'+(Math.max(...a)<=255?8:Math.max(...a)<=65535?16:32)+'_t '+name+'[] = {'+a.join(',')+'};';
  const shared=offsets.every(v=>v===0);
  const data=[literal(payload),shared?'':array('answerOffset',offsets),array('answerLength',lengths)].join('\n');
  const bounds=axes.map(v=>v.map(String));
  const frozen={kind:'stdout-table',partial,domains:bounds,cases:rows.length,steps:budget.steps,
    bytes:end,unpacked_bytes:MAX_BYTES*8-budget.remaining,shared_prefix:shared,sha256:digest(payload),
    index_sha256:digest(JSON.stringify([bounds,offsets,lengths]))};
  if(budget.hits)frozen.memo_hits=budget.hits;
  return {axes,data,frozen,pointer:shared?'answer':'answer+answerOffset[row]',size:'answerLength[row]'};
}
// Replace constant calls inside an entry that still consumes live input.
function reduceCalls(fs){
  const main=fs.at(-1);
  if(fs.length<2||main.deep||!main.params.length||!eligible(fs))return null;
  const defs=new Map(fs.slice(0,-1).map((f,i)=>[f.name,i]));
  const budget={steps:0,remaining:MAX_BYTES};
  let pending=false,failed=false;
  const values=[];
  function expr(e,argument=false){
    if(!e)return e;
    if(e.k==='binary'||e.k==='logic'){
      const a=expr(e.a,argument),b=expr(e.b,argument);
      if(argument&&a.k==='num'&&b.k==='num'&&['+','-','*'].includes(e.op)){
        const v=e.op==='+'?a.v+b.v:e.op==='-'?a.v-b.v:a.v*b.v;
        if(fits(v))return {k:'num',line:e.line,v};
      }
      return {...e,a,b};
    }
    if(e.k==='index')return {...e,index:expr(e.index)};
    if(e.k!=='call')return e;
    const args=e.args.map(a=>expr(a,true)),target=defs.get(e.name);
    if(target===undefined)return {...e,args};
    if(e.need||e.fits?.some(Boolean)||!args.every(a=>a.k==='num'&&fits(a.v))||failed){
      pending=true;return {...e,args};
    }
    const inputs=args.map(a=>a.v);
    const result=run(fs.slice(0,target+1),inputs,budget);
    if(!result){pending=failed=true;return {...e,args}}
    values.push({helper:e.name,arguments:inputs.map(String),value:String(result.value)});
    return {k:'num',line:e.line,v:result.value};
  }
  const body=xs=>xs.map(s=>{
    const copy={...s};
    if(s.e)copy.e=expr(s.e);
    if(s.index)copy.index=expr(s.index);
    if(s.body)copy.body=body(s.body);
    if(s.yes){copy.yes=body(s.yes);copy.no=body(s.no)}
    return copy;
  });
  const reduced={...main,body:body(main.body)};
  if(!values.length||failed)return null;
  return {functions:pending?[...fs.slice(0,-1),reduced]:[reduced],
    frozen:{kind:'constant-calls',calls:values,steps:budget.steps,memo_hits:budget.hits}};
}
module.exports=Object.assign(capture,{family,reduceCalls});
