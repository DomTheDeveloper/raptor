'use strict';

// Jump over a complete tail recursion whose observed finite differences
// eventually vanish. All coefficients below are computed exactly in JS.
const limit=(1n<<63n)-1n;
const decline=Symbol('not an exact finite-difference jump');
function need(ok){if(!ok)throw decline}
const plain=x=>x&&!x.check&&!x.num&&!x.flow&&!x.act&&!x.wraps&&!x.within&&
  !x.fit&&!x.nonzero&&!x.changed&&!x.out&&x.low==null&&x.high==null&&
  x.floor==null&&x.ceiling==null;
const ref=(e,name)=>plain(e)&&e.k==='name'&&e.name===name;
const scalar=p=>plain(p)&&p.type==='int'&&p.declaration==='int'&&!p.domain;
const checked=n=>{need(-limit<=n&&n<=limit);return n};

function recognize(fn,env){
  const m=fn.params.length,loop=fn.body[m],end=fn.body[m+1];
  need(m>=1&&m<=8&&fn.body.length===m+2&&loop?.lowered&&loop.k==='while'&&
    plain(loop)&&loop.body.length===2*m&&plain(end)&&end.k==='return'&&
    scalar(fn)&&fn.mode==='finite'&&!fn.deep&&!fn.service&&!fn.resources&&
    !fn.externalIO&&!fn.fields&&!fn.gives&&!fn.probe&&!fn.risky&&!fn.maybe&&
    !fn.failures.length&&!fn.requires.length&&!fn.pacts?.length&&!fn.assertions?.length);
  const cond=loop.e;
  need(plain(cond)&&cond.k==='binary'&&cond.op==='>'&&plain(cond.a)&&cond.a.k==='name'&&
       plain(cond.b)&&cond.b.k==='num'&&cond.b.v===0n);
  const state=fn.body.slice(0,m),next=loop.body.slice(0,m),assign=loop.body.slice(m);
  const index=state.findIndex(s=>s.name===cond.a.name);
  need(index>=0&&new Set([...state,...next].map(s=>s.name)).size===2*m);
  const dec=next[index].e;
  need(plain(dec)&&dec.k==='binary'&&dec.op==='-'&&ref(dec.a,cond.a.name)&&
    plain(dec.b)&&dec.b.k==='num'&&dec.b.v>0n&&dec.b.v<=limit);
  const step=dec.b.v;
  // Only the countdown can have a constrained type. Every update starts
  // positive, so the final value is at least 1-step and never increases.
  const ids=fn.params.map((p,i)=>{
    const s=state[i],t=next[i],u=assign[i],v=env.get(p.name);
    for(const q of [p,s]){
      need(scalar(q)||(i===index&&plain(q)&&q.type==='int'&&q.domain&&
        q.domain[0]<=1n-step&&q.domain[1]<=limit));
    }
    need(s.k==='var'&&s.original===p.name&&ref(s.e,p.name)&&
      plain(t)&&t.k==='let'&&t.type==='int'&&!t.domain&&
      plain(u)&&u.k==='set'&&u.name===s.name&&ref(u.e,t.name)&&
      v&&!v.size&&v.lo>=-limit-1n&&v.hi<=limit);
    return v.id;
  });
  // Last coordinate is the invariant 1, for constant offsets.
  const unit=i=>Array.from({length:m+1},(_,j)=>i===j?1n:0n);
  let visits=0;
  function affine(e){
    need(++visits<=192&&plain(e));
    if(e.k==='num'){const r=unit(m);r[m]=checked(e.v);return r}
    if(e.k==='name'){
      const i=state.findIndex(s=>s.name===e.name);need(i>=0);return unit(i);
    }
    need(e.k==='binary'&&['+','-','*'].includes(e.op));
    let a=affine(e.a),b=affine(e.b);
    if(e.op==='*'){
      if(a.slice(0,m).some(Boolean))[a,b]=[b,a];
      need(!a.slice(0,m).some(Boolean));
      return b.map(x=>checked(a[m]*x));
    }
    return a.map((x,j)=>checked(e.op==='+'?x+b[j]:x-b[j]));
  }
  const delta=next.map(s=>affine(s.e));delta.push(unit(m));
  delta.forEach((r,i)=>r[i]--);
  // For output row R and simultaneous transition A, the terms are
  // R, R(A-I), R(A-I)^2, ... . Only the observed row must vanish.
  let row=affine(end.e);
  const rows=[];
  while(row.some(Boolean)){
    need(rows.length<=m);
    rows.push(row);
    row=row.map((_,j)=>checked(row.reduce((a,c,i)=>a+c*delta[i][j],0n)));
  }
  need(rows.length>=2);
  return {ids,rows,index,step};
}

module.exports=function recjump(fn,env,line,cli){
  if(cli||!fn.body[fn.params.length]?.lowered)return false;
  let plan;
  try{plan=recognize(fn,env)}catch(e){if(e===decline)return false;throw e}
  const {ids,rows,index,step}=plan;
  const n=ids[index];
  ids.forEach((id,i)=>{if(i!==index&&rows.every(r=>!r[i]))line("(void)"+id+";")});
  line('// Tail recurrence jump by finite differences.');
  let indent='    ';
  const emit=text=>line(indent+text);
  // All arithmetic in the source is mathematical integer arithmetic.
  // Overflow at any speculative intermediate requests the original exact path.
  let serial=0;
  function op(which,a,b){
    const name='jumpValue'+serial++;
    emit('__int128 '+name+';');
    emit('if (__builtin_'+which+'_overflow('+a+', '+b+', &'+name+')) return false;');
    return name;
  }
  function project(row){
    const first=row.findIndex(c=>c!==0n);
    if(row[first]===1n&&first<ids.length&&!row.slice(first+1).some(Boolean))return ids[first];
    let dot=null;
    row.forEach((c,i)=>{
      if(c===0n)return;
      // Products of two signed 64-bit operands fit signed 128 bits.
      const x=i===ids.length?'(__int128('+c+'LL))':'(__int128('+ids[i]+') * '+c+'LL)';
      dot=dot===null?x:op('add',dot,x);
    });
    return dot;
  }
  function finish(sum){
    if(ids.includes(sum)){emit("foldResult = "+sum+";");return}
    emit('if ('+sum+' < INT64_MIN || '+sum+' > INT64_MAX) return false;');
    emit('foldResult = int64_t('+sum+');');
  }
  // For one transition R*A = R + R*(A-I), both evaluated on the
  // original state. Narrow only the final sum, even on this short path.
  line('int64_t foldResult;');
  // For two unit projections followed by a constant second difference,
  // try the whole polynomial in words. A missed intermediate can cancel,
  // so retry with the wide projection even if only the linear term failed.
  const cheap=rows.length===3&&rows[2].slice(0,-1).every(c=>!c)&&
      rows.slice(0,2).every(r=>r.filter(Boolean).length===1&&r.includes(1n));
  if(cheap){
    line('if (__builtin_expect('+n+' <= '+step+'LL, 1)) {');
    emit('if (__builtin_expect(__builtin_add_overflow('+n+' > 0 ? '+project(rows[1])+' : 0, '+project(rows[0])+', &foldResult), 0)) return false;');
  }else{
    line('if ('+n+' <= 0) {');
    finish(project(rows[0]));
    line('} else if (__builtin_expect('+n+' <= '+step+'LL, 1)) {');
    emit('if (__builtin_expect(__builtin_add_overflow('+project(rows[1])+', '+project(rows[0])+', &foldResult), 0)) return false;');
  }
  line('} else {');
  if(cheap){
    const c=rows[2].at(-1);
    // 31 bits bound t*(t-1). Shrink further until the quadratic term fits.
    let end=(1n<<31n)-1n;
    while(end*(end-1n)/2n*(c<0n?-c:c)>limit)end>>=1n;
    emit('const int64_t t = ('+n+' - 1) / '+step+'LL + 1;');
    emit('int64_t linear, total;');
    emit('if (__builtin_expect(t > '+end+'LL || __builtin_mul_overflow(t, '+project(rows[1])+', &linear) ||');
    emit('    __builtin_add_overflow(linear, '+project(rows[0])+', &total) ||');
    emit('    __builtin_add_overflow(total, ((t * (t - 1)) / 2) * '+c+'LL, &foldResult), 0)) {');
    indent+='    ';
  }
  emit('const __int128 jumpCount = ('+n+' - 1) / '+step+'LL + 1;');
  let choose='jumpCount',sum=null;
  rows.forEach((row,k)=>{
    if(k>=2){
      const prod=op('mul',choose,'(jumpCount - '+(k-1)+')');
      choose='jumpChoose'+k;
      emit('const __int128 '+choose+' = '+prod+' / '+k+';');
    }
    const dot=project(row);
    const term=k===0?dot:op('mul',choose,dot);
    sum=sum===null?term:op('add',sum,term);
  });
  finish(sum);
  if(cheap)line('    }');
  line('}');
  return true;
};
