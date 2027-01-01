'use strict';
// Preserve checked prefix semantics. A pure full producer whose arithmetic
// always fits is a function of its index. Only in this case can we substitute
// it at reads or drop iterations. Only private fixed storage is eligible.
module.exports=function periodSum(f,env,lib){
 const {bounds,range,L,H,lit}=lib;
 const miss=Symbol(),need=b=>{if(!b)throw miss};
 try{
  const body=f.body, [init,loop,ret]=body.slice(-3), pre=body.slice(0,-3);
  const clean=s=>s&&!s.rc&&!s.release&&!s.view&&!s.grows&&!s.blank&&!s.counts&&!s.nonzero;
  const name=(e,n)=>e?.k==='name'&&!e.top&&!e.within&&e.name===n;
  const plain=s=>clean(s)&&s.k==='for'&&!s.from&&s.start===0n&&
    Number.isSafeInteger(s.count)&&s.count>=64&&s.count<=1000000&&!env.has(s.name);
  need(plain(loop)&&clean(init)&&init.k==='var'&&init.type==='int'&&init.e.k==='num'&&
    init.e.v===0n&&!init.domain&&init.floor===undefined&&init.ceiling===undefined&&
    !env.has(init.name)&&init.name!==loop.name&&clean(ret)&&ret.k==='return'&&name(ret.e,init.name));
  const step=loop.body.at(-1);
  need(clean(step)&&step.k==='set'&&step.name===init.name&&step.e?.k==='binary'&&
    step.e.op==='+'&&name(step.e.a,init.name)&&!step.e.top&&!step.e.within);
  const n=BigInt(loop.count),idx={id:'oi',d:[0n,n-1n]},arrays=new Map(),params=new Map(env);
  const valid=(s,x)=>{let [lo,hi]=bounds(s);need(x.d[0]>=lo&&x.d[1]<=hi)};
  let budget=2048;
  function binary(o,a,b){
    need(['+','-','*','/','%'].includes(o));
    if(o==='/'||o==='%')need(a.d[0]>=0n&&b.d[0]>0n);
    const d=range(o,a.d,b.d);need(d);return {o,a,b,d};
  }
  function replace(x,index){
    need(--budget>0);
    if(x===idx)return index;
    if(!x.o)return x;
    return binary(x.o,replace(x.a,index),replace(x.b,index));
  }
  function read(e,vars,canRead){
    need(--budget>0&&e&&!e.top&&!e.within);
    if(e.k==='num'){need(e.v>=L&&e.v<=H);return {k:e.v,d:[e.v,e.v],id:lit(e.v)}}
    if(e.k==='name'){need(vars.has(e.name));return vars.get(e.name)}
    if(e.k==='index'){
      const a=arrays.get(e.name);need(canRead&&a?.x);
      const i=read(e.index,vars,false);
      need(i.d[0]>=0n&&i.d[1]<n);return replace(a.x,i);
    }
    need(e.k==='binary');return binary(e.op,read(e.a,vars,canRead),read(e.b,vars,canRead));
  }
  function statements(lines,ind,write){
    let vars=new Map(params),mutable=new Map();
    need(!arrays.has(ind)&&ind!==init.name);
    vars.set(ind,idx);
    for(const s of lines){
      need(clean(s)&&s.name!==init.name);
      const x=read(s.e,vars,!write);
      if(s.k==='put'){
        const a=arrays.get(s.name);
        need(write&&a&&!a.x&&name(s.index,ind)&&!s.at?.top);valid(a.q,x);a.x=x;
      }else if(s.k==='let'||s.k==='var'){
        need(s.type==='int'&&!vars.has(s.name)&&!arrays.has(s.name));valid(s,x);
        vars.set(s.name,x);if(s.k==='var')mutable.set(s.name,s);
      }else{
        need(s.k==='set'&&mutable.has(s.name));valid(mutable.get(s.name),x);vars.set(s.name,x);
      }
    }
    return vars;
  }
  if(pre.length){
    need(pre.length>=2&&pre.length<=17);
    for(const a of pre.slice(0,-1)){
      need(clean(a)&&a.k==='array'&&a.type==='int['+loop.count+']'&&a.exact===loop.count&&
        !a.cells?.nonzero&&!a.cells?.bool&&!arrays.has(a.name)&&!env.has(a.name)&&a.name!==init.name);
      const q=a.cells||{};valid(q,read(a.e,params,false));arrays.set(a.name,{q});
    }
    const fill=pre.at(-1);need(plain(fill)&&fill.count===loop.count);
    statements(fill.body,fill.name,true);
    for(const a of arrays.values())need(a.x);
  }
  const rhs=read(step.e.b,statements(loop.body.slice(0,-1),loop.name,false),true);
  const safe=x=>x.d[0]*n>=L&&x.d[1]*n<=H;
  need(safe(rhs));valid(f,{d:[rhs.d[0]*n,rhs.d[1]*n]});
  // period(x,m) certifies x(i+P)==x(i) mod m. m=0 requires equality.
  // Addition, subtraction and multiplication preserve congruence.
  // Nonnegative truncating division by d consumes a factor d in the modulus.
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
  function period(x,m=0n){
    need(--budget>0&&m<(1n<<100n));
    if(x===idx)return m;
    if(!x.o)return 1n;
    if(x.o==='%'||x.o==='/'){
      const d=x.b.k;
      if(!d)return 0n;
      return period(x.a,x.o==='/'?d*m:m&&d%m===0n?m:d);
    }
    const a=period(x.a,m),b=period(x.b,m);
    if(!a||!b)return 0n;
    const t=a/gcd(a,b)*b;
    return t>n?0n:t;
  }
  const parts=[];
  function split(x){
    if(x.o==='+'&&safe(x.a)&&safe(x.b)){split(x.a);split(x.b)}
    else parts.push(x);
  }
  split(rhs);
  need(parts.length<=16);
  const terms=parts.map(x=>({x,p:period(x)}));
  if(!terms.every(t=>t.p&&t.p*2n<=n)){
    need(arrays.size&&terms.some(t=>!t.p||t.p>=n));
    // A complete producer with a single output can instead be recomputed.
    // Only a short arithmetic DAG is eligible for this trade.
    need(arrays.size===1&&budget>=1950&&loop.body.length===1);
    terms.splice(0,terms.length,{x:rhs,p:n});
  }
  const u=x=>x.d[0]>=0n&&x.d[1]<=4294967295n;
  function emit(x){
    need(--budget>0);
    if(!x.o)return x.id;
    const a=emit(x.a),b=emit(x.b);
    return u(x)&&u(x.a)&&u(x.b)?'((long)((unsigned)'+a+x.o+'(unsigned)'+b+'))':'('+a+x.o+b+')';
  }
  let code='__int128 osum=0;\n';
  for(const {x,p} of terms){
    const expr=emit(x);
    for(const [count,mul] of [[p,n/p],[n%p,1n]]){
      if(!count)continue;
      code+='{long part=0;for(long oi=0;oi<'+count+'L;oi++)part+='+expr+';osum+=(__int128)part*'+mul+'L;}\n';
    }
  }
  return {code:code+'return (long)osum;',note:{function:f.name,op:'checked finite reduction',
      length:loop.count,arraysRemoved:arrays.size,periods:terms.map(t=>Number(t.p)),
      evaluations:terms.map(t=>Number(t.p+n%t.p))}};
 }catch(e){if(e!==miss)throw e;return null}
};

