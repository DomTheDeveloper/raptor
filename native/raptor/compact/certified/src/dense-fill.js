'use strict';
// A rectangular pair of counted loops with only integer stores. Prove
// both coordinates, every intermediate, and every store before emitting
// unsigned 32-bit expressions that the C++ compiler can vectorize.
const max=(1n<<32n)-1n;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.check&&
  !x.act&&!x.nonzero&&!x.auto&&!x.path;
const ref=(x,k)=>plain(x)&&!x.fit&&x.k==='name'&&x.name===k;
const literal=(x,n)=>plain(x)&&!x.fit&&x.k==='num'&&x.v===n;
const unrestricted=x=>plain(x)&&!x.fit&&x.k==='var'&&x.type==='int'&&
  x.declaration==='int'&&!x.domain&&x.floor==null&&x.ceiling==null&&
  x.high==null&&x.low==null;
function counted(s,k){
  if(!k||!plain(s)||s.fit||s.k!=='while'||s.counter?.name!==k||
     !plain(s.e)||s.e.fit||s.e.k!=='binary'||s.e.op!=='<'||!ref(s.e.a,k))return false;
  const t=s.body.at(-1);
  return plain(t)&&!t.fit&&t.k==='set'&&t.name===k&&plain(t.e)&&!t.e.fit&&
    t.e.k==='binary'&&t.e.op==='+'&&ref(t.e.a,k)&&literal(t.e.b,1n);
}

module.exports=function denseFill(s,env,fresh,line){
  const i=s.counter.name,[col,inner]=s.body,j=col?.name,outer=env.get(i);
  if(s.body.length!==3||!unrestricted(outer?.decl)||!counted(s,i)||
     !unrestricted(col)||!literal(col.e,0n)||env.has(j)||!counted(inner,j))return false;
  const scope=new Map(env);
  function value(x){
    if(!plain(x)||x.fit)return null;
    if(x.k==='num'&&x.v>=0n&&x.v<=max)return {id:x.v+'u',hi:x.v};
    if(x.k==='name'){
      const v=scope.get(x.name);
      if(v&&!v.size&&v.lo>=0n&&v.hi<=max)return {id:'uint32_t('+v.id+')',hi:v.hi};
    }
    if(x.k!=='binary')return null;
    const a=value(x.a),b=value(x.b);
    if(!a||!b)return null;
    let hi;
    if(x.op==='+')hi=a.hi+b.hi;
    else if(x.op==='*')hi=a.hi*b.hi;
    else if(x.op==='%'&&x.b.k==='num'&&b.hi>0n)hi=b.hi-1n;
    else return null;
    return hi<=max?{id:'('+a.id+' '+x.op+' '+b.id+')',hi}:null;
  }
  // Simple invariant limits only. Neither counter is in scope for them.
  const end=e=>((e.k==='name'&&e.name!==i&&e.name!==j)||e.k==='num')&&value(e);
  const rows=end(s.e.b),cols=end(inner.e.b);
  if(!rows||!cols||!rows.hi||!cols.hi)return false;
  const r=fresh(),c=fresh();
  scope.set(i,{id:r,lo:0n,hi:rows.hi-1n});
  scope.set(j,{id:c,lo:0n,hi:cols.hi-1n});
  const stores=[],body=inner.body.slice(0,-1);
  for(let p=0;p<body.length;++p){
    let put=body[p],expr=put.e,fit=max;
    if(put.k==='let'){
      // A bounded cell assignment can introduce a temporary with fit
      // obligations. Admit only the full unsigned type and prove the fit.
      const tmp=put;
      put=body[++p];
      if(!plain(tmp)||!put||!ref(put.e,tmp.name)||scope.has(tmp.name)||
         !['u8','u16','u32'].includes(tmp.declaration)||tmp.domain?.[0]!==0n||
         tmp.domain[1]!==((1n<<BigInt(tmp.declaration.slice(1)))-1n)||
         tmp.floor!=null||tmp.ceiling!=null||tmp.low!=null||tmp.high!=null||
         tmp.fit&&(!Array.isArray(tmp.fit)||tmp.fit.some(f=>!(f.k==='under'&&f.limit===0n||f.k==='over'&&f.limit===tmp.domain[1]))))return false;
      expr=tmp.e;
      fit=tmp.domain[1];
    }
    if(!plain(put)||put.fit||put.release||put.k!=='put')return false;
    const dst=env.get(put.name),v=value(expr),idx=value(put.index);
    if(!dst?.own||!dst.size||dst.owner||dst.room||dst.packed||!v||!idx||
       idx.hi>=dst.size.lo||dst.lo>0n||v.hi>dst.hi||v.hi>fit)return false;
    stores.push(dst.id+'['+idx.id+'] = '+dst.type+'('+v.id+');');
  }
  if(!stores.length)return false;
  // A previous computation may have changed the outer counter. Its lower
  // bound is checked at run time and it is left untouched on empty ranges.
  line('if ('+outer.id+' < '+rows.id+') { // checked rectangular fill');
  line('    if ('+outer.id+' < 0) return false;');
  line('    for (uint32_t '+r+'=uint32_t('+outer.id+'); '+r+' < '+rows.id+'; ++'+r+') {');
  line('        for (uint32_t '+c+'=0; '+c+' < '+cols.id+'; ++'+c+') {');
  for(const store of stores)line('            '+store);
  line('        }');
  line('    }');
  line('    '+outer.id+' = '+rows.id+';');
  line('}');
  return true;
};
