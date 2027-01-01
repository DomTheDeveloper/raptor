'use strict';
// Batch eight independent calls to a bounded integer recurrence. Each
// result is a bit, appended to an exact left fold. Only collect arguments
// independent of that fold. Model all expression magnitudes with BigInt.
// At each back edge, extinguished lanes are zeroed before reuse.
const miss=Symbol('not a bounded map');
const need=x=>{if(!x)throw miss};
const MAX=(1n<<63n)-1n,offset=1n<<26n;
function node(x,kind,fields){
  need(x&&x.k===kind);
  const allowed=fields.split(' ');
  for(const k of Object.keys(x))need(k==='k'||k==='line'||allowed.includes(k)||x[k]===undefined);
}
function number(x){node(x,'num','v');need(x.v>=0n&&x.v<=MAX);return x.v}
function ref(x){node(x,'name','name');return x.name}
function op(x,k){node(x,'binary','op a b site');need(x.op===k)}
function variable(x,kind){
  node(x,kind,'name e type declaration counts inferred');
  need(x.type==='int'&&x.declaration==='int');
}
function plan(s,env,functions){
  node(s,'for','name start count body');
  need(s.count===8&&!env.has(s.name));
  const last=s.body.at(-1),defs=s.body.slice(0,-1);
  node(last,'set','name e');
  const acc=env.get(last.name);
  variable(acc?.decl,'var');
  need(acc.lo===-MAX-1n&&acc.hi===MAX);
  op(last.e,'+');op(last.e.a,'*');
  need(number(last.e.a.a)===2n&&ref(last.e.a.b)===last.name);
  const call=last.e.b;
  node(call,'call','name args fits');
  need(!call.fits||call.fits.every(x=>x==null));
  const f=functions.find(h=>h.name===call.name);
  need(f&&f!==functions.at(-1)&&f.declaration==='int'&&!f.gives&&!f.service&&!f.unit&&
    !f.maybe&&!f.fields&&!f.requires.length&&!f.when&&!f.assertions.length&&f.params.length===call.args.length);
  for(const p of f.params)need(p.type==='int'&&Object.keys(p).every(k=>['name','type','declaration','line'].includes(k)));
  const visible=new Set([s.name]);
  function local(e){
    if(e.k==='num'){number(e);return}
    if(e.k==='name'){const n=ref(e);need(n!==last.name&&(visible.has(n)||env.has(n)&&!env.get(n).size));return}
    op(e,e.op);need(['+','-','*','/','%'].includes(e.op));local(e.a);local(e.b);
  }
  for(const x of defs){
    variable(x,'let');local(x.e);need(!visible.has(x.name)&&!env.has(x.name));visible.add(x.name);
  }
  call.args.forEach(local);
  const [counter,w,result]=f.body.slice(-3),init=f.body.slice(0,-3);
  variable(counter,'var');need(counter.counts&&number(counter.e)===0n);
  node(w,'while','counter body e');op(w.e,'<');
  need(ref(w.e.a)===counter.name);
  const bound=f.params.findIndex(p=>p.name===ref(w.e.b));
  need(bound>=0&&env.has(ref(call.args[bound]))&&env.get(call.args[bound].name).hi<=MAX);
  node(result,'return','e');need(number(result.e)===1n);
  const step=w.body.at(-1),stop=w.body.at(-2);
  node(step,'set','name e');op(step.e,'+');
  need(step.name===counter.name&&ref(step.e.a)===counter.name&&number(step.e.b)===1n);
  node(stop,'if','e yes no');need(stop.yes.length===1&&!stop.no.length);
  node(stop.yes[0],'return','e');need(number(stop.yes[0].e)===0n);
  op(stop.e,'>');op(stop.e.a,'-');need(number(stop.e.b)===0n);
  const threshold=number(stop.e.a.b),squares=stop.e.a.a,coords=new Set();
  function norm(e){
    if(e.op==='+'){op(e,'+');norm(e.a);norm(e.b);return}
    op(e,'*');need(ref(e.a)===ref(e.b));coords.add(e.a.name);
  }
  norm(squares);
  need(init.length>0&&init.length<=8&&init.length===coords.size);
  let r=1n;while(r*r<threshold)r*=2n;
  const values=new Map(),states=new Map(),body=[];
  for(const [i,x] of init.entries()){
    variable(x,'var');need(coords.has(x.name)&&!states.has(x.name)&&number(x.e)===0n);
    const id='state'+i;
    values.set(x.name,{id,m:r});states.set(x.name,id);
  }
  for(const [i,p] of f.params.entries())if(i!==bound)values.set(p.name,{id:'param'+i,m:offset});
  function calculate(e){
    if(e.k==='name'){const v=values.get(ref(e));need(v);return v}
    if(e.k==='num'){const m=number(e);return {m,id:'(V{} + '+m+'LL)'}}
    op(e,e.op);
    const a=calculate(e.a),b=calculate(e.b);
    let m,rhs=b.id;
    if(e.op==='*')m=a.m*b.m;
    else if(e.op==='+'||e.op==='-')m=a.m+b.m;
    else{
      need(e.op==='/');const d=number(e.b);need(d>0n&&!(d&(d-1n)));
      m=a.m/d;rhs=d+'LL';
    }
    need(m<=MAX);
    const id='term'+body.length;
    body.push('const V '+id+' = '+a.id+' '+e.op+' '+rhs+';');
    return {id,m};
  }
  for(const x of w.body.slice(0,-2)){
    if(x.k==='let'){variable(x,'let');need(!values.has(x.name))}
    else{node(x,'set','name e');need(states.has(x.name))}
    const v=calculate(x.e);
    // Capture a variable read before any following update can change it.
    const id='term'+body.length;
    body.push('const V '+id+' = '+v.id+';');
    values.set(x.name,{id,m:v.m});
  }
  const length=calculate(squares);
  body.push('live &= '+length.id+' <= '+threshold+'LL;');
  for(const [n,id] of states)body.push(id+' = '+values.get(n).id+' & live;');
  return {acc,defs,states,args:call.args,bound,body};
}
module.exports=function batch(s,env,functions,line,expr,lit){
  if(s.count!==8)return false;
  let p;
  try{p=plan(s,env,functions)}catch(e){if(e===miss)return false;throw e}
  const {acc,defs,states,args,bound,body}=p;
  line('#if defined(__AVX512DQ__) && defined(__GNUC__) && !defined(__clang__)');
  line('{ // batched guarded map');
  line('using V = long long __attribute__((vector_size(64)));');
  args.forEach((a,i)=>{if(i!==bound)line('V param'+i+'{};')});
  line('for(int lane=0;lane<8;lane++){');
  const scope=new Map(env).set(s.name,{lo:BigInt(s.start),hi:BigInt(s.start)+7n,id:'('+lit(BigInt(s.start))+'+lane)'});
  for(const x of defs)scope.set(x.name,expr(x.e,scope));
  args.forEach((a,i)=>{
    if(i===bound)return;
    const e=expr(a,scope);
    line('if (__int128('+e.id+') < -'+offset+' || __int128('+e.id+') > '+offset+') return false;');
    line('param'+i+'[lane]='+e.id+';');
  });
  line('}');
  for(const id of states.values())line('V '+id+'{};');
  line('V live = V{} - 1LL;');
  line('for(int64_t t=0;t<'+env.get(args[bound].name).id+';++t){');
  for(const text of body)line('    '+text);
  line('    if (!__builtin_ia32_cvtq2mask512(live)) break;');
  line('}');
  line('const unsigned bits=__builtin_ia32_cvtq2mask512(live);');
  line('for(int lane=0;lane<8;++lane){');
  line('    const __int128 u=__int128('+acc.id+')*2 + ((bits>>lane)&1);');
  line('    if (u<INT64_MIN || u>INT64_MAX) return false;');
  line('    '+acc.id+'=int64_t(u);');
  line('}');
  line('}');
  line('#else');
  return true;
};
