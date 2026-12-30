'use strict';
// Exact finite differences of an observed polynomial under a checked state
// transition. A vanishing symbolic polynomial is required, never an empirical fit.
// See proofs/structure/PolynomialJump.lean for the identity and trip count.
const MAX=(1n<<63n)-1n,MIN=-MAX-1n,WIDE=(1n<<127n)-1n;
const decline=Symbol('retain source loop');
function need(ok){if(!ok)throw decline}
const abs=x=>x<0n?-x:x;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.check&&!x.act&&!x.path&&
  !x.fit&&!x.rc&&!x.view&&!x.hands&&!x.nonzero&&!x.changed&&!x.out&&
  x.low==null&&x.high==null&&x.floor==null&&x.ceiling==null;
const scalar=x=>plain(x)&&x.type==='int'&&!x.domain&&(!x.declaration||x.declaration==='int');
const pure=f=>scalar(f)&&f.mode==='finite'&&!f.unit&&!f.maybe&&!f.deep&&!f.fields&&
  !f.externalIO&&!f.service&&!f.resources&&!f.risky&&!f.probe&&!f.gives&&!f.when&&
  !f.requires?.length&&!f.assertions?.length&&!f.failures?.length&&!f.pacts?.length&&
  !f.handled?.length&&!f.demands?.length;

// Monomials are sorted strings of single-character variable IDs. The empty
// key denotes a constant. Explicit limits cap expansion for adversarial inputs.
function ring(){
  let work=0;
  const integer=x=>{need(typeof x==='bigint'&&abs(x)<=MAX);return x};
  const num=x=>x===0n?new Map():new Map([['',integer(x)]]);
  const variable=x=>new Map([[x,1n]]);
  function put(p,k,c){
    need(++work<=48000&&k.length<=12);
    const a=integer((p.get(k)||0n)+c);
    if(a===0n)p.delete(k);else p.set(k,a);
    need(p.size<=96);
  }
  function add(p,q,sign=1n){
    const out=new Map(p);
    for(const [k,c] of q)put(out,k,sign*c);
    return out;
  }
  function mul(p,q){
    const out=new Map();
    for(const [i,a] of p)for(const [j,b] of q)put(out,[...i,...j].sort().join(''),a*b);
    return out;
  }
  function subst(p,values){
    let out=num(0n);
    for(const [key,c] of p){
      let term=num(c);
      for(const x of key)term=mul(term,values.get(x)??variable(x));
      out=add(out,term);
    }
    return out;
  }
  function constant(p){need(p.size===0||p.size===1&&p.has(''));return p.get('')??0n}
  return {num,variable,add,mul,subst,constant};
}

function recognize(fn,env,functions){
  need(pure(fn)&&fn.params.length>0&&fn.params.length<=8&&fn.body.length<=14);
  const loop=fn.body.at(-2),ret=fn.body.at(-1),cond=loop.e;
  need(plain(loop)&&loop.k==='while'&&loop.body.length<=24&&plain(ret)&&ret.k==='return'&&
    plain(cond)&&cond.k==='binary'&&['<','>','<=','>='].includes(cond.op));
  const {num,variable,add,mul,subst,constant}=ring();
  const sub=(a,b)=>add(a,b,-1n);
  const vars=new Map(),initial=new Map(),scope=new Map(),locals=new Map(),intervals=new Map();
  const names=new Map(functions.slice(0,-1).map(f=>[f.name,f]));
  const called=new Set();
  let serial=0,nodes=0;
  const fresh=()=>String.fromCharCode(65+serial++);
  for(const p of fn.params){
    const v=env.get(p.name),x=fresh();
    need(plain(p)&&p.type==='int'&&v&&!v.size&&v.lo>=MIN&&v.lo<=v.hi&&v.hi<=MAX);
    vars.set(x,v);
    scope.set(p.name,variable(x));
  }
  const entry=new Map(scope);
  function read(e,bindings,depth=0){
    need(++nodes<=384&&plain(e));
    if(e.k==='num')return num(e.v);
    if(e.k==='name'){need(bindings.has(e.name));return bindings.get(e.name)}
    if(e.k==='call'){
      const f=names.get(e.name);
      need(depth<4&&f&&pure(f)&&!e.need&&!e.fits?.some(Boolean)&&f.params.every(scalar)&&
        f.params.length===e.args.length&&f.body.length===1&&plain(f.body[0])&&f.body[0].k==='return');
      called.add(f.name);
      const args=new Map(f.params.map((p,i)=>[p.name,read(e.args[i],bindings,depth+1)]));
      return read(f.body[0].e,args,depth+1);
    }
    need(e.k==='binary'&&['+','-','*'].includes(e.op));
    const a=read(e.a,bindings,depth),b=read(e.b,bindings,depth);
    return e.op==='+'?add(a,b):e.op==='-'?sub(a,b):mul(a,b);
  }
  for(const s of fn.body.slice(0,-2)){
    need(plain(s)&&['var','let'].includes(s.k)&&!scope.has(s.name));
    const x=fresh();
    if(!scalar(s)){
      // The frontend can retain the declared range of a recursive counter.
      // Prove every store to it, including the last one, below.
      const p=fn.params.find(a=>a.name===s.original);
      need(loop.lowered&&s.type==='int'&&s.domain&&p?.domain&&s.e.k==='name'&&s.e.name===p.name&&
        s.domain[0]===p.domain[0]&&s.domain[1]===p.domain[1]);
      intervals.set(x,s.domain);
    }
    initial.set(x,read(s.e,entry));
    locals.set(s.name,x);
    entry.set(s.name,initial.get(x));
    scope.set(s.name,variable(x));
  }
  const output=read(ret.e,scope);
  const left=read(cond.a,scope),right=read(cond.b,scope);
  // The loop runs exactly while this integer distance is positive.
  let gap=cond.op.startsWith('<')?sub(right,left):sub(left,right);
  if(cond.op.endsWith('='))gap=add(gap,num(1n));
  const next=new Map(scope),assigned=new Set(),temps=new Set();
  // One nested counted sum. Keep the accumulator multiplied by D for
  // the outer transition. It cannot be read by the bounds or by any
  // increment. No rational intermediate is rounded between iterations.
  let innerScale=1n,innerDegree=null,innerBound;
  function nested(){
    const [j,inner,inc]=loop.body;
    need(loop.body.length===3&&scalar(j)&&j.k==='var'&&!scope.has(j.name)&&
      plain(j.e)&&j.e.k==='num'&&j.e.v===0n&&plain(inner)&&inner.k==='while'&&
      plain(inner.e)&&inner.e.k==='binary'&&inner.e.op==='<'&&
      plain(inner.e.a)&&inner.e.a.k==='name'&&inner.e.a.name===j.name&&
      inner.body.length===2&&plain(inc)&&inc.k==='set'&&inc.name===cond.a.name&&
      cond.a.k==='name'&&cond.op==='<'&&locals.has(inc.name));
    const [sum,step]=inner.body;
    need(plain(sum)&&sum.k==='set'&&locals.has(sum.name)&&sum.name!==inc.name&&
      ret.e.k==='name'&&ret.e.name===sum.name&&!intervals.size&&
      plain(step)&&step.k==='set'&&step.name===j.name);
    const x=locals.get(inc.name),acc=locals.get(sum.name),y=fresh();
    const inside=new Map(scope).set(j.name,variable(y));
    const vx=scope.get(inc.name),vy=variable(y),va=scope.get(sum.name);
    need(constant(initial.get(x))>=0n&&constant(sub(read(inc.e,scope),vx))===1n&&
      constant(sub(read(step.e,inside),vy))===1n);
    const bound=read(inner.e.b,scope);
    innerBound=subst(bound,initial);
    // The inner count is a nonnegative polynomial in the outer counter
    // and nonnegative inputs. Negative or changing limits need a split.
    for(const [key,c] of bound)need(c>=0n&&[...key].every(k=>k===x||vars.get(k)?.lo>=0n));
    need([...gap.keys()].every(k=>!k.includes(acc)));
    let delta=sub(read(sum.e,inside),va);
    need([...delta.keys()].every(k=>!k.includes(acc)));
    const terms=[],zero=new Map([[y,num(0n)]]),shift=new Map([[y,add(vy,num(1n))]]);
    while(delta.size){
      need(terms.length<8);
      terms.push(subst(delta,zero));
      delta=sub(subst(delta,shift),delta);
    }
    // Summing binomial(j,k) over 0 <= j < m gives binomial(m,k+1).
    innerDegree=terms.length;
    for(let i=2;i<=innerDegree;i++)innerScale*=BigInt(i);
    let value=va,falling=num(1n),weight=innerScale;
    for(const [k,a] of terms.entries()){
      falling=mul(falling,sub(bound,num(BigInt(k))));
      weight/=BigInt(k+1);
      value=add(value,mul(mul(falling,a),num(weight)));
    }
    initial.set(acc,mul(initial.get(acc),num(innerScale)));
    next.set(sum.name,value);
    next.set(inc.name,add(vx,num(1n)));
  }
  if(loop.body.some(s=>s.k==='while'))nested();
  else for(const s of loop.body){
    need(plain(s));
    if(s.k==='set'){
      need(locals.has(s.name)||temps.has(s.name));
      if(locals.has(s.name)){
        const x=locals.get(s.name);
        if(intervals.has(x))need(!assigned.has(x));
        assigned.add(x);
      }
    }else{
      need((s.k==='let'||s.k==='var')&&scalar(s)&&!next.has(s.name));
      temps.add(s.name);
    }
    // Read from the environment after every earlier assignment. This also
    // respects the temporary bindings of simultaneous tail-call arguments.
    next.set(s.name,read(s.e,next));
  }
  const transition=new Map([...locals].map(([name,x])=>[x,next.get(name)]));
  const advance=p=>subst(p,transition);
  const stride=constant(sub(gap,advance(gap)));
  need(stride>0n);
  for(const [x,[lo,hi]] of intervals){
    const delta=sub(transition.get(x),variable(x));
    if(!delta.size)continue;
    need(constant(delta)===-stride&&sub(gap,variable(x)).size===0&&lo<=1n-stride&&hi<=MAX);
  }
  const distance=subst(gap,initial);
  // Detect eventually vanishing differences of the result, even if some
  // unobserved state does not have a polynomial solution. Periodic schedules
  // are split by the actual step count modulo the selected period.
  let period,rows;
  for(const p of [1,2,3,4,6,8]){
    const candidate=[];
    let term=output;
    while(term.size&&candidate.length<=8){
      candidate.push(term);
      let shifted=term;
      for(let i=0;i<p;i++)shifted=advance(shifted);
      term=sub(shifted,term);
    }
    if(!term.size){period=p;rows=candidate;break}
  }
  need(period!==undefined);
  const degree=Math.max(0,rows.length-1);
  // Convert the Newton series to a single integer numerator per phase.
  // k! divides degree! and (q)_k / k! is the exact binomial coefficient.
  let scale=1n;
  for(let k=2;k<=degree;k++)scale*=BigInt(k);
  const ticks=fresh();
  const phases=[];
  for(let r=0;r<period;r++){
    let result=num(0n),falling=num(1n),weight=scale;
    for(let k=0;k<rows.length;k++){
      const atStart=subst(rows[k],initial);
      result=add(result,mul(mul(atStart,falling),num(weight)));
      if(k<degree){
        falling=mul(falling,sub(variable(ticks),num(BigInt(k))));
        weight/=BigInt(k+1);
      }
    }
    if(r+1<period)rows=rows.map(advance);
    // The same parameter may be the countdown's starting value and
    // the live trip count. Merge them before bounding intermediate sums.
    if(period===1&&stride===1n&&distance.size===1){
      const [[x,c]]=distance;
      if(c===1n&&vars.get(x)?.lo>=0n)result=subst(result,new Map([[ticks,distance]]));
    }
    phases.push(result);
  }
  scale*=innerScale;
  // Cancel only an exact common factor shared by every phase.
  let g=scale;
  for(const poly of phases)for(const coefficient of poly.values()){
    let b=abs(coefficient);
    while(b)[g,b]=[b,g%b];
  }
  if(g>1n){
    scale/=g;
    for(const poly of phases)for(const [key,v] of poly)poly.set(key,v/g);
  }
  // A complete formula can cost more than a single update. Specialize
  // the earliest changing step directly from the original transition.
  // Keep only inexpensive results and preserve all outer input checks.
  let shortcut;
  if(degree>=2||period>1){
    const unit=p=>{
      if(p?.size!==1)return;
      const [[x,c]]=p;
      return c===1n&&vars.has(x)?x:undefined;
    };
    const count=unit(distance),cols=unit(innerBound);
    const empty=subst(output,initial);
    let target=1n,short=subst(advance(output),initial);
    if(innerDegree!=null&&sub(short,empty).size===0){
      short=subst(advance(advance(output)),initial);
      target=2n;
    }
    const known=new Map();
    if(count&&stride===1n)known.set(count,num(target));
    if(cols&&cols!==count)known.set(cols,num(1n));
    short=subst(short,known);
    if(short.size<=3&&[...short.keys()].every(k=>k.length<=2)&&
        [...short.values()].every(c=>c%innerScale===0n)){
      for(const [k,v] of short)short.set(k,v/innerScale);
      shortcut={target,short,count:vars.get(count),empty:!empty.size,column:cols!==count?vars.get(cols):undefined};
    }
  }
  return {vars,distance,stride,period,degree,scale,innerDegree,ticks,phases,shortcut,helpers:[...called]};
}

// Split an even denominator across products of consecutive integers.
// Only use the word path if exact polynomial division leaves no residual
// variable and the full quotient fits. Test integer roots on the symbolic
// coefficients, never on observed arguments or benchmark output.
function splitPairs(plan){
  const {phases,period,scale,vars}=plan;
  if(period!==1||scale%4n!==0n)return null;
  const poly=phases[0],keys=[...poly.keys()];
  const symbols=new Set(keys.join(''));
  if(symbols.size!==1)return null;
  const [x]=symbols,v=vars.get(x);
  if(!v||v.lo<0n||v.hi>4294967286n)return null;
  let a=Array.from({length:Math.max(...keys.map(k=>k.length))+1},
    (_,i)=>poly.get(x.repeat(i))||0n);
  // Ascending coefficients. An exact zero remainder certifies each root.
  function divide(src,r){
    const out=Array(src.length-1);
    let y=src.at(-1);
    for(let i=src.length-2;i>=0;i--){out[i]=y;y=src[i]+r*y}
    return y===0n?out:null;
  }
  let odd=scale,bound=1n;
  const pairs=[];
  while(!(odd&1n)){
    if(a.length<3)return null;
    let found=false;
    for(let r=-8n;r<8n;r++){
      const one=divide(a,r),two=one&&divide(one,r+1n);
      if(!two)continue;
      const half=t=>(t-r)*(t-r-1n)/2n;
      // Consecutive integer factors give a nonnegative even product.
      // Their maximum on an interval occurs at an endpoint.
      const l=half(v.lo),h=half(v.hi);
      bound*=l>h?l:h;
      a=two;odd/=2n;pairs.push(Number(r));found=true;break;
    }
    if(!found)return null;
  }
  if(a.length!==1||a[0]<=0n||bound*a[0]/odd>MAX)return null;
  return {pairs,id:v.id,factor:a[0],odd};
}

function inverseOdd(odd){
  const mask=(1n<<64n)-1n;
  let inv=1n;
  for(let j=0;j<6;j++)inv=(inv*(2n-odd*inv))&mask;
  need((inv*odd&mask)===1n);
  return inv;
}

function generate(plan,cli,lit){
  const {vars,distance,stride,period,degree,scale,ticks,phases}=plan;
  const lines=['// Polynomial jump, degree '+degree+', period '+period+'.'];
  const split=splitPairs(plan);
  if(split){
    // Cast before subtracting. A negative factor is represented modulo
    // 2^64. The product before shifting lies in [0,2^64) for each pair.
    const part=r=>'uint64_t('+split.id+')'+(r<0?' + '+(-r)+'ULL':r>0?' - '+r+'ULL':'');
    // The roots are extracted in increasing order. Reuse H(y) = y(y-1)/2
    // at repeated roots, and H(y+1) - y = H(y) at adjacent ones. This
    // subtraction holds modulo 2^64 even when y itself is negative.
    const halves=new Map();
    const terms=split.pairs.map(r=>{
      if(halves.has(r))return halves.get(r);
      const id='pjHalf'+halves.size;
      const rhs=halves.has(r-1)?halves.get(r-1)+' - ('+part(r)+')':
        '('+part(r)+') * ('+part(r+1)+') >> 1';
      lines.push('const uint64_t '+id+' = '+rhs+';');
      halves.set(r,id);
      return id;
    });
    const scaleWord=BigInt.asUintN(64,inverseOdd(split.odd)*split.factor);
    lines.push('const int64_t foldResult = int64_t('+terms.join(' * ')+' * '+scaleWord+'ULL);');
    plan.pairedRoots=split.pairs;
    return lines;
  }
  const narrow=v=>v.lo>=MIN&&v.hi<=MAX;
  let serial=0;
  function temp(){need(serial<132);return 'pj'+serial++}
  const c=x=>({id:lit(x),lo:x,hi:x});
  function op(k,a,b){
    if(k==='+'&&b.lo===0n&&b.hi===0n)return a;
    if(k==='+'&&a.lo===0n&&a.hi===0n||k==='*'&&a.lo===1n&&a.hi===1n)return b;
    if(k==='*'&&b.lo===1n&&b.hi===1n)return a;
    const products=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi];
    const lo=k==='+'?a.lo+b.lo:products.reduce((x,y)=>x<y?x:y);
    const hi=k==='+'?a.hi+b.hi:products.reduce((x,y)=>x>y?x:y);
    const id=temp();
    if(lo < -WIDE-1n || hi > WIDE){
      need(!cli);
      lines.push('__int128 '+id+';',
        'if (__builtin_'+(k==='+'?'add':'mul')+'_overflow('+a.id+', '+b.id+', &'+id+')) return false;');
      return {id,lo:-WIDE-1n,hi:WIDE};
    }
    const type=narrow({lo,hi})&&narrow(a)&&narrow(b)?'int64_t':'__int128';
    lines.push('[[maybe_unused]] const '+type+' '+id+' = '+type+'('+a.id+') '+k+' '+type+'('+b.id+');');
    return {id,lo,hi};
  }
  // Multivariate Horner evaluation. Pick the most frequently used factor
  // first to reduce multiplication count, with no dependence on sample data.
  function value(p){
    const counts=new Map();
    for(const key of p.keys())for(const x of key)counts.set(x,(counts.get(x)||0)+1);
    if(!counts.size)return c(p.get('')||0n);
    const x=[...counts].reduce((a,b)=>a[1]>=b[1]?a:b)[0];
    const factor=new Map(),rest=new Map();
    for(const [key,v] of p){
      if(key.includes(x))factor.set(key.replace(x,''),v);
      else rest.set(key,v);
    }
    return op('+',op('*',value(factor),vars.get(x)),value(rest));
  }
  const p=BigInt(period);
  const usesCount=period!==1||[...phases[0].keys()].some(key=>key.includes(ticks));
  lines.push('int64_t foldResult;');
  let branch=0;
  if(usesCount||plan.shortcut){
    const d=value(distance);
    if(plan.shortcut){
      const {target,short,column,count,empty}=plan.shortcut;
      // The count is itself the result on the first two inputs.
      const identity=empty&&count===d&&d.lo===0n&&d.hi>=1n&&stride===1n&&target===1n&&
        short.size===1&&short.get('')===1n;
      const at=lines.length;
      const guard=identity?'uint64_t('+d.id+') <= 1':stride===1n?d.id+' == '+target:
        '(__int128('+d.id+') > '+lit(stride*(target-1n))+' && __int128('+d.id+') <= '+lit(target*stride)+')';
      // Keep the inexpensive arm together at the start of the function.
      lines.push('if (__builtin_expect('+guard+(column?' && '+column.id+' == 1':'')+', 1)) {');
      const special=identity?d:value(short);
      if(narrow(special)){
        lines.push('    foldResult = '+special.id+';','} else {');
        branch=lines.length;
        if(count===d&&stride===1n&&d.lo<=target&&target<=d.hi)plan.defer={id:d.id,branch};
      }else lines.length=at;
    }
    const trips=x=>x>0n?(x-1n)/stride+1n:0n;
    const lo=trips(d.lo),hi=trips(d.hi);
    let id=d.id;
    if(d.lo<0n||stride!==1n){
      // Do not form distance+stride-1, which can overflow at the top end.
      const rhs=stride===1n?id:'('+id+' - 1) / '+lit(stride)+' + 1';
      lines.push('const auto pjCount = '+(d.lo>0n?rhs:id+' > 0 ? '+rhs+' : 0')+';');
      id='pjCount';
    }
    if(period>1){
      lines.push('const unsigned pjPhase = unsigned('+id+' % '+period+');');
      if(degree>0)lines.push('const auto pjCycles = '+id+' / '+period+';');
      id='pjCycles';
    }
    vars.set(ticks,{id,lo:lo/p,hi:hi/p});
  }
  for(const [i,poly] of phases.entries()){
    if(period>1)lines.push(i===period-1?'else {':(i?'else ':'')+'if (pjPhase == '+i+') {');
    const start=lines.length;
    const a=value(poly);
    let rhs=scale===1n?a.id:'('+a.id+' / '+lit(scale)+')';
    if(!narrow({lo:a.lo/scale,hi:a.hi/scale})){
      need(!cli);
      lines.push('if ('+rhs+' < INT64_MIN || '+rhs+' > INT64_MAX) return false;');
    }else if(scale>1n){
      // The Newton numerator is exactly divisible. Remove the factors of
      // two and recover the low word of the quotient using the odd factor.
      // The range proof above makes that word sufficient even for negatives.
      let odd=scale,bits=0;
      while(!(odd&1n)){odd>>=1n;bits++}
      const inv=inverseOdd(odd);
      const low=bits?'uint64_t(__uint128_t('+a.id+') >> '+bits+')':'uint64_t('+a.id+')';
      lines.push('const uint64_t pjBits = '+low+' * '+inv+'ULL;');
      // Avoid implementation-defined unsigned-to-signed conversions.
      rhs=a.lo>=0n?'pjBits':'int64_t(pjBits & INT64_MAX) + (pjBits >> 63 ? INT64_MIN : 0)';
    }
    lines.push('foldResult = int64_t('+rhs+');');
    if(period>1){
      for(let j=start;j<lines.length;j++)lines[j]='    '+lines[j];
      lines.push('}');
    }
  }
  if(branch){
    for(let j=branch;j<lines.length;j++)lines[j]='    '+lines[j];
    lines.push('}');
  }
  plan.shortStep=branch?Number(plan.shortcut.target):0;
  return lines;
}

module.exports=function polynomialJump(fn,env,line,cli,lit,functions=[fn],details,defer){
  if(fn.body.at(-2)?.k!=='while'||fn.body.at(-1)?.k!=='return')return false;
  try{
    const plan=recognize(fn,env,functions);
    const lines=generate(plan,cli,lit);
    // No prologue edits until generation has succeeded. Only a direct
    // argument can be tested before its check, never a derived distance.
    if(defer&&plan.defer)lines.splice(plan.defer.branch,0,...defer(plan.defer.id));
    lines.forEach(line);
    if(details)Object.assign(details,{kind:'polynomial-jump',degree:plan.degree,
      period:plan.period,stride:String(plan.stride),helpers:plan.helpers,
      ...(plan.pairedRoots?{pairedRoots:plan.pairedRoots}:{}),
      ...(plan.shortStep?{shortStep:plan.shortStep}:{}),
      ...(plan.innerDegree==null?{}:{innerDegree:plan.innerDegree})});
    return true;
  }catch(e){
    if(e===decline)return false;
    throw e;
  }
};
