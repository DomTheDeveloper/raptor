'use strict';
// A bounded, counted loop with a sequence of affine residue updates.
// Compute all residues from the state at the top of the iteration. This
// breaks the dependency chain while preserving every intermediate read.
// A proof failure leaves the original loop to the ordinary word emitter.
const limit=2147483647n;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&
  !x.act&&!x.nonzero&&!x.auto&&!x.path;
const name=(x,n)=>plain(x)&&x.k==='name'&&x.name===n;
const op=(x,o)=>plain(x)&&x.k==='binary'&&x.op===o;
const literal=x=>plain(x)&&x.k==='num'&&x.v>=0n&&x.v<=limit;
const scalar=x=>plain(x)&&x.type==='int'&&x.declaration==='int'&&!x.domain&&
  x.floor==null&&x.ceiling==null&&x.high==null&&x.low==null;
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const miss=Symbol('unsupported affine stream');
function need(v){if(!v)throw miss}
function interval(id,lo,hi){
  need(lo>=-limit&&lo<=hi&&hi<=limit);
  return {id,lo,hi};
}
function affine(s){
  if(!plain(s)||s.k!=='set'||!op(s.e,'%')||!literal(s.e.b)||s.e.b.v===0n)return null;
  const x=s.e.a;
  if(!op(x,'+'))return null;
  const [prod,c]=literal(x.b)?[x.a,x.b]:[x.b,x.a];
  if(!literal(c)||!op(prod,'*'))return null;
  const [v,a]=literal(prod.b)?[prod.a,prod.b]:[prod.b,prod.a];
  return literal(a)&&name(v,s.name)?{a:a.v,c:c.v,m:s.e.b.v}:null;
}

module.exports=function stream(s,env,fresh,line,fn){
  if(fn.service||fn.gives||!plain(s)||s.k!=='while'||!s.counter||
     !op(s.e,'<')||!name(s.e.a,s.counter.name)||s.e.b.k!=='name'||!plain(s.e.b))return false;
  const steps=s.body.slice(0,-1),idx=s.counter.name,stop=s.e.b.name,end=env.get(stop);
  const step=s.body.at(-1),iter=env.get(idx);
  if(!end||end.size||end.lo<0n||end.hi>limit||idx===stop||
     !plain(step)||step.k!=='set'||step.name!==idx||!op(step.e,'+')||
     !name(step.e.a,idx)||!literal(step.e.b)||step.e.b.v!==1n||
     !scalar(iter?.decl)||iter.decl.k!=='var')return false;
  const updates=steps.filter(x=>affine(x));
  if(updates.length<2)return false;
  const state=updates[0].name,mod=affine(updates[0]).m,initial=env.get(state);
  if(!scalar(initial?.decl)||initial.decl.k!=='var'||state===idx||state===stop)return false;

  try{
    // All external writes besides the state and counter are additive.
    // Their step sizes may depend on locals and on the residue sequence,
    // but not on the current accumulators. Predicates may read anything.
    const increments=new Map(),terms=new Map();
    let a=1n,c=0n;
    for(const x of updates){
      const u=affine(x);
      need(x.name===state&&u.m===mod);
      a=u.a*a%mod;
      c=(u.a*c+u.c)%mod;
      terms.set(x,{a,c});
    }
    const out=[],put=str=>out.push(str);
    const stateId=fresh(),seed=fresh(),j=fresh(),acc=new Map();
    function inspect(body,outer){
      for(const x of body){
        need(plain(x));
        if(x.k==='if'){inspect(x.yes,false);inspect(x.no,false);continue}
        if(x.k==='let'||x.k==='var'){need(scalar(x)&&!env.has(x.name));continue}
        need(x.k==='set'&&x.name!==idx&&x.name!==stop);
        if(x.name===state){need(outer&&terms.has(x));continue}
        if(!env.has(x.name))continue;
        const v=env.get(x.name);
        need(scalar(v.decl)&&v.decl.k==='var'&&v.decl.e.k==='num'&&plain(v.decl.e));
        need((op(x.e,'+')||op(x.e,'-'))&&name(x.e.a,x.name));
        if(!acc.has(x.name)){
          acc.set(x.name,{v,id:fresh(),start:v.decl.e.v});
          increments.set(x.name,0n);
        }
      }
    }
    inspect(steps,true);
    function expr(x,vars){
      need(plain(x));
      if(x.k==='num')return interval(String(x.v),x.v,x.v);
      if(x.k==='name'){
        if(vars.has(x.name))return vars.get(x.name);
        need(!acc.has(x.name));
        const v=env.get(x.name);
        need(v&&!v.size);
        return interval('int32_t('+v.id+')',v.lo,v.hi);
      }
      need(x.k==='binary');
      const l=expr(x.a,vars),r=expr(x.b,vars),id='('+l.id+' '+x.op+' '+r.id+')';
      if(x.op==='+')return interval(id,l.lo+r.lo,l.hi+r.hi);
      if(x.op==='-')return interval(id,l.lo-r.hi,l.hi-r.lo);
      if(x.op==='*'){
        const v=[l.lo*r.lo,l.lo*r.hi,l.hi*r.lo,l.hi*r.hi];
        return interval(id,v.reduce(min),v.reduce(max));
      }
      if(x.op==='%'){
        need(literal(x.b)&&r.lo>0n);
        const m=r.lo-1n;
        return interval(id,l.lo<0n?-m:0n,l.hi>0n?m:0n);
      }
      need(['==','!=','>','>=','<','<='].includes(x.op));
      return interval(id,0n,1n);
    }
    function walk(body,vars,emit){
      for(const x of body){
        if(x.k==='if'){
          if(emit)put('if ('+expr(x.e,vars).id+') {');
          const yes=new Map(vars),no=new Map(vars);
          walk(x.yes,yes,emit);
          if(emit)put('} else {');
          walk(x.no,no,emit);
          if(emit)put('}');
          for(const [key,v] of vars){
            const l=yes.get(key),r=no.get(key);
            vars.set(key,interval(v.id,min(l.lo,r.lo),max(l.hi,r.hi)));
          }
        }else if(terms.has(x)){
          // state and coefficients are nonnegative. For a power of two
          // reducing a 32-bit unsigned product loses no needed low bits.
          // Otherwise (m-1)^2 + m-1 < 2^62 for m < 2^31.
          if(!emit)continue;
          const u=terms.get(x),power=(mod&(mod-1n))===0n;
          const product='('+u.a+(power?'u':'ULL')+' * '+seed+' + '+u.c+'u)';
          put(stateId+' = int32_t('+product+(power?' & '+(mod-1n)+'u':' % '+mod+'u')+');');
        }else if(x.k==='set'&&acc.has(x.name)){
          const amount=expr(x.e.b,vars);
          if(emit)put(acc.get(x.name).id+' '+x.e.op+'= '+amount.id+';');
          else increments.set(x.name,increments.get(x.name)+max(-amount.lo,amount.hi));
        }else{
          const e=expr(x.e,vars);
          if(x.k==='set')need(vars.has(x.name));
          else need(!vars.has(x.name));
          const id=x.k==='set'?vars.get(x.name).id:emit?fresh():'';
          if(emit)put((x.k==='set'?'':'int32_t ')+id+' = '+e.id+';');
          vars.set(x.name,interval(id,e.lo,e.hi));
        }
      }
    }
    const vars=new Map([[idx,interval(j,0n,end.hi)],[state,interval(stateId,0n,mod-1n)]]);
    walk(steps,new Map(vars),false);
    put('{ // checked affine stream');
    put('if ('+iter.id+' != 0 || uint64_t('+initial.id+') >= '+mod+'u) return false;');
    put('int32_t '+stateId+' = int32_t('+initial.id+');');
    for(const [key,t] of acc){
      // Sum the magnitudes of *all* possible increments in each iteration.
      // This also bounds every partial sum within conditional branches.
      const radius=end.hi*increments.get(key);
      vars.set(key,interval(t.id,t.start-radius,t.start+radius));
      put('if ('+t.v.id+' != '+t.start+') return false;');
      put('int32_t '+t.id+' = '+t.start+';');
    }
    put('for (int32_t '+j+'=0; '+j+' < int32_t('+end.id+'); ++'+j+') {');
    put('const uint32_t '+seed+' = uint32_t('+stateId+');');
    walk(steps,vars,true);
    put('}');
    put(iter.id+' = '+end.id+';');
    put(initial.id+' = '+stateId+';');
    for(const t of acc.values())put(t.v.id+' = '+t.id+';');
    put('}');
    for(const x of out)line(x);
    return true;
  }catch(e){if(e===miss)return false;throw e}
};
