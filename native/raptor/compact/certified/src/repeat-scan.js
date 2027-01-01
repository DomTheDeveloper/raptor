'use strict';
// One complete, successful scan has h' = A*h+B (mod m), where A is the
// per-byte coefficient raised to the input length. Only h crosses trips.
// Local control and early exits may not depend on h or the trip counter.
// Compose this exact transformation by squaring for the remaining trips.
const clean=x=>x&&!x.flow&&!x.wraps&&!x.num&&!x.within&&!x.check&&!x.act;
const bin=(e,o)=>clean(e)&&e.k==='binary'&&e.op===o;
const literal=(e,v)=>clean(e)&&e.k==='num'&&e.v===v;
const named=(e,n)=>clean(e)&&e.k==='name'&&e.name===n;
const max=(1n<<63n)-1n;
module.exports=function scan(s,env,fresh,line){
  if(!s.counter||!clean(s)||!bin(s.e,'<')||s.e.b.k!=='name'||!clean(s.e.b))return null;
  const k=s.counter.name,idx=env.get(k),stop=env.get(s.e.b.name),step=s.body.at(-1);
  if(!idx?.decl?.counts||idx.hi>max||!stop||stop.size||stop.lo<0n||stop.hi>max||
    !named(s.e.a,k)||k===s.e.b.name||!clean(step)||step.k!=='set'||step.name!==k||
    !bin(step.e,'+')||!named(step.e.a,k)||!literal(step.e.b,1n))return null;
  const parts=s.body.slice(0,-1),loop=parts.find(x=>x.k==='for');
  if(!clean(loop)||!loop.from||loop.body.length<2)return null;
  const input=env.get(loop.from);
  if(!input?.size||input.type!=='uint8_t'||input.own||env.has(loop.name))return null;
  const [v,set]=loop.body.slice(-2),h=set.name,acc=env.get(h);
  if(!clean(v)||v.k!=='let'||env.has(v.name)||!clean(set)||set.k!=='set'||!bin(set.e,'%')||
     !clean(acc?.decl)||acc.decl.k!=='var'||acc.decl.declaration!=='int'||acc.decl.domain||
     acc.lo!==-max-1n||acc.hi!==max||h===k||h===s.e.b.name)return null;
  const m=set.e.b.v,t=set.e.a;
  if(typeof m!=='bigint'||!literal(set.e.b,m)||m<2n||m>2147483647n||!bin(t,'+')||
     !literal(t.b,m)||!bin(t.a,'%')||!literal(t.a.b,m)||!named(t.a.a,v.name))return null;
  function pure(e){
    return clean(e)&&(e.k==='num'||e.k==='name'&&e.name!==h&&e.name!==k||
      ['binary','logic'].includes(e.k)&&pure(e.a)&&pure(e.b));
  }
  function local(x){
    if(!clean(x)||!pure(x.e))return false;
    if(x.k==='if')return x.yes.every(local)&&x.no.every(local);
    return x.k==='return'||(['set','let','var'].includes(x.k)&&!env.has(x.name));
  }
  if(!parts.every(x=>x===loop||local(x))||!loop.body.slice(0,-2).every(local))return null;
  let expr=v.e;
  while(bin(expr,'+')&&pure(expr.b))expr=expr.a;
  if(!bin(expr,'*')||!named(expr.a,h)||!clean(expr.b)||expr.b.k!=='num'||
     expr.b.v<0n||expr.b.v>max)return null;
  const seed=fresh();
  line('const int64_t '+seed+'='+acc.id+'; // repeated affine scan');
  return ()=>{
    line('if ('+idx.id+'>=0 && '+idx.id+'<'+stop.id+') {');
    line('    constexpr uint64_t mod='+m+';');
    line('    uint64_t a=1, factor='+expr.b.v%m+';');
    line('    for (uint64_t n='+input.size.id+'; n; n>>=1) {');
    line('        if (n&1) a=a*factor%mod;');
    line('        factor=factor*factor%mod;');
    line('    }');
    line('    if ('+input.size.id+') {');
    line('        uint64_t y='+acc.id+', x=('+seed+' % int64_t(mod)+int64_t(mod))%mod;');
    line('        uint64_t b=y+mod-a*x%mod;');
    line('        for (uint64_t r='+stop.id+'-'+idx.id+'; r; r>>=1) {');
    line('            if(r&1) y=(a*y+b)%mod;');
    line('            b=b*(a+1)%mod; a=a*a%mod;');
    line('        }');
    line('        '+acc.id+'=int64_t(y);');
    line('    }');
    line('    '+idx.id+'='+stop.id+';');
    line('}');
  };
};
