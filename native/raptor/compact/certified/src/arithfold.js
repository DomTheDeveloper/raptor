'use strict';
// Whole-body integer identities. The caller checks each input and requirement.
// Only erase unbounded local stores and exact expressions with no live checks.
const skip=Symbol('not a closed scalar fold');
const need=ok=>{if(!ok)throw skip};
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&!x.act;
const unrestricted=x=>plain(x)&&x.type==='int'&&x.declaration==='int'&&!x.domain&&
  !x.nonzero&&x.floor==null&&x.ceiling==null&&x.low==null&&x.high==null;
const U32=4294967295n,MAX=9223372036854775807n;
function matches(e,p){
  if(!plain(e))return false;
  if(typeof p==='bigint')return e.k==='num'&&e.v===p;
  if(typeof p==='string')return e.k==='name'&&e.name===p;
  return Array.isArray(p)&&e.k===(p[0]==='and'?'logic':'binary')&&
    e.op===p[0]&&matches(e.a,p[1])&&matches(e.b,p[2]);
}
const set=(s,n,p)=>plain(s)&&s.k==='set'&&s.name===n&&matches(s.e,p);
const ret=(s,p)=>plain(s)&&s.k==='return'&&matches(s.e,p);
const branch=(s,p,no=0)=>plain(s)&&s.k==='if'&&matches(s.e,p)&&s.yes.length===1&&s.no.length===no;
const loop=(s,p,size)=>plain(s)&&s.k==='while'&&matches(s.e,p)&&s.body.length===size;
const small=x=>{need(typeof x==='bigint'&&x>=0n&&x<=U32);return x};

module.exports=function arithfold(fn,env,line,lit,columns=false){
  const body=fn.body,[a,b,c,d,e]=body;
  if(!unrestricted(fn)||fn.service||fn.fields||fn.maybe||fn.externalIO||fn.deep||
     fn.params.some(p=>p.type!=='int'||!plain(p))||body.length<2||body.length>9)return false;
  try{
    function input(name){
      const v=env.get(name);
      need(v&&v.lo>=0n&&v.lo<=v.hi&&v.hi<=U32);
      return v;
    }
    const names=new Set(env.keys());
    function local(s,p){
      need(unrestricted(s)&&s.k==='var'&&!names.has(s.name)&&matches(s.e,p));
      names.add(s.name);
      return s.name;
    }
    const lines=[];
    function finish(expr){
      lines.push('const int64_t foldResult = '+expr+';');
      lines.forEach(line);
      return true;
    }
    if(a.k==='if')return piecewise(body,input,finish,lit);
    if(a.k!=='var')return false;
    // s*(s+1)/2 + t = (s*s + (s+2*t))/2. The product is even before
    // moving t inside. Widen the square and the combined offset only.
    if(columns&&body.length===2&&a.e.op==='+'&&b.e?.op==='+'){
      const x=a.e.a?.name,y=a.e.b?.name,t=b.e.b?.name;
      const left=input(x),right=input(y),offset=input(t),sum=left.hi+right.hi;
      const s=local(a,['+',x,y]);
      need(ret(b,['+',['/',['*',s,['+',s,1n]],2n],t]));
      need(sum+2n*offset.hi<=U32&&sum*(sum+1n)+2n*offset.hi<=MAX);
      lines.push('const uint32_t base = uint32_t('+left.id+') + uint32_t('+right.id+');');
      return finish('(uint64_t(base) * base + (base + 2u * uint32_t('+offset.id+'))) / 2u');
    }
    // Divide by a small, positive, runtime divisor. The reciprocal table
    // is exact throughout the admitted range, including multiples of n.
    if((body.length===4||body.length===2)&&a.e.op==='+'&&a.e.a?.op==='%'){
      const divisor=a.e.a.a?.name,m=small(a.e.a.b?.v),ceil=body.length===2;
      const src=ceil?b.e?.a?.a?.a?.name:b.e?.a?.name;
      const p=input(divisor),t=input(src),scale=1n<<31n;
      need(m>=2n&&m<=256n&&(t.hi+(ceil?m-1n:0n))*m<scale);
      const n=local(a,['+',['%',divisor,m],1n]);
      if(ceil)need(ret(b,['/',['-',['+',src,n],1n],n]));
      else{
        const q=local(b,['/',src,n]),r=local(c,['%',src,n]),next=['+',q,1n];
        need(ret(d,['+',['*',['*',['-',n,r],q],q],['*',['*',r,next],next]])||
             ret(d,['+',['+',['*',['*',n,q],q],['*',['*',2n,r],q]],r]));
      }
      const reciprocals=Array.from({length:Number(m)},(_,i)=>(scale+BigInt(i))/BigInt(i+1)+'u');
      lines.push('const uint32_t index = uint32_t('+p.id+') % '+m+'u;');
      // For positive x and d, ceil(x/d) = 1 + floor((x-1)/d).
      // The guard already proves x-1 is nonnegative, and the result
      // is at most x. The admitted range (x+m-1)*m < 2^31 with m >= 2
      // proves that the dividend and incremented quotient fit uint32_t.
      // Narrow before subtracting so Zen 4 uses a single 32-bit divide.
      // Columns can use parallel reciprocal products across independent rows.
      const direct=ceil&&t.lo>0n&&!columns;
      if(direct)lines.push('#if defined(__x86_64__) && defined(__tune_znver4__)',
        'const uint32_t quotient = 1u + (uint32_t('+t.id+') - 1u) / (index + 1u);','#else');
      lines.push(
        // Feed the adjusted dividend to the wide product without narrowing
        // the guarded input. The quotient/remainder path still divides u32.
        ceil?'const uint64_t total = uint64_t('+t.id+') + index;':
             'const uint32_t total = uint32_t('+t.id+');');
      // One integer divide supplies both values on Zen 4.
      if(!ceil)lines.push('#if defined(__x86_64__) && defined(__tune_znver4__)',
        'const uint32_t quotient = total / (index + 1u);',
        'const uint32_t remainder = total % (index + 1u);','#else');
      lines.push('static constexpr uint32_t reciprocals[] = {'+reciprocals.join(',')+'};',
        'const uint32_t quotient = (uint64_t(total) * reciprocals[index]) >> 31;');
      if(direct)lines.push('#endif');
      if(ceil)return finish('quotient');
      lines.push('const uint32_t remainder = total - quotient * (index + 1u);','#endif');
      return finish('int64_t(quotient) * (total + remainder) + remainder');
    }
    const n=a.e.name;
    // For a nonnegative remainder loop both live values stay in u32.
    // Each step preserves their common divisors, so the terminal x divides
    // both original operands. Divide first and widen only the final product.
    if(a.e.k==='name'&&b.k==='var'&&b.e.k==='name'&&c?.k==='while'&&
       (body.length===4||body.length===5)&&!fn.resources){
      const second=b.e.name,left=input(n),right=input(second);
      const x=local(a,n),y=local(b,second);
      need(loop(c,['>',y,0n],3));
      const [tmp,first,next]=c.body,t=local(tmp,['%',x,y]);
      need(set(first,x,y)&&set(next,y,t));
      const product=body.length===5;
      if(product)need(left.hi*right.hi<=MAX&&branch(d,['>',x,0n])&&
        ret(d.yes[0],['/',['*',n,second],x])&&ret(e,0n));
      else need(ret(d,x));
      return finish(require('./wordselect.js').euclid(left,right,product,lines));
    }
    if((body.length===5||body.length===8)&&a.e.k==='binary'&&a.e.op==='%'&&d.k==='var'){
      // Complete two squares before multiplying. A single literal radix
      // splits the inputs into two coordinates. In Z, the equivalent form
      // needs two products instead of six. Bound each difference first.
      const left=a.e.a.name,right=b.e?.a?.name,m=small(a.e.b.v);
      need(m>0n);
      const x=local(a,['%',left,m]),y=local(b,['%',right,m]);
      const u=local(c,['/',left,m]),v=local(d,['/',right,m]);
      const l=input(left),r=input(right);
      const high=(l.hi>r.hi?l.hi:r.hi)/m,low=m-1n;
      if(body.length===8){
        // The same coordinate split with two absolute differences.
        // Neither subtraction can reach INT_MIN, even in the untaken arm.
        const t=local(e,0n),[p,q,z]=body.slice(5);
        need(high+low<=2147483647n&&branch(p,['>',x,y],1)&&
          set(p.yes[0],t,['-',x,y])&&set(p.no[0],t,['-',y,x])&&
          branch(q,['>',u,v])&&ret(q.yes[0],['+',t,['-',u,v]])&&ret(z,['+',t,['-',v,u]]));
        if(l.hi<=2147483647n&&r.hi<=2147483647n&&m<=2147483647n){
          // Subtract the two quotient coordinates before computing the
          // residue coordinate.  a-b = m*(a/m-b/m) + (a%m-b%m).
          // Both inputs and each product q*m are nonnegative <= INT_MAX;
          // their differences therefore fit i32.  The residual difference
          // is bounded by m-1, independent of the width of the inputs.
          lines.push('const int32_t highDiff = int32_t(uint32_t('+l.id+') / '+m+'u) - int32_t(uint32_t('+r.id+') / '+m+'u);',
            'const int32_t lowDiff = int32_t('+l.id+') - int32_t('+r.id+') - highDiff * '+m+';');
          return finish('__builtin_abs(highDiff) + __builtin_abs(lowDiff)');
        }
        const diff=op=>'__builtin_abs(int(uint32_t('+l.id+') '+op+' '+m+'u) - int(uint32_t('+r.id+') '+op+' '+m+'u))';
        return finish(diff('%')+' + '+diff('/'));
      }
      const square=z=>['*',z,z];
      need(ret(e,['-',['+',['+',['+',square(x),square(y)],square(u)],square(v)],
        ['*',2n,['+',['*',x,y],['*',u,v]]]]));
      const cap=high*high+low*low;
      need(cap<=MAX);
      const type=cap<=2147483647n?'int32_t':'int64_t';
      for(const [name,op] of [['lowDiff','%'],['highDiff','/']])
        lines.push('const '+type+' '+name+' = '+type+'(uint32_t('+l.id+') '+op+' '+m+'u) - '+
          type+'(uint32_t('+r.id+') '+op+' '+m+'u);');
      return finish('lowDiff*lowDiff + highDiff*highDiff');
    }
    if(a.e.k==='binary'&&a.e.op==='%'&&body.length===5&&d.k==='while'){
      // Repeating clamp(x + delta, 0, cap) is one clamp after the
      // first step because the shift never changes sign.
      const first=a.e.a.name,second=b.e?.a?.name,m=small(a.e.b.v),k=small(b.e?.b?.v);
      const level=local(a,['%',first,m]),gain=local(b,['%',second,k]);
      const count=small(c.e?.v),i=local(c,count);
      need(m&&k&&count>=2n&&loop(d,['>',i,0n],4)&&ret(e,level));
      const [inc,limit,dec,next]=d.body;
      const cap=small(limit.e?.b?.v),cost=small(dec.e?.b?.v);
      need(cap>=cost&&set(inc,level,['+',level,gain])&&
        branch(limit,['>',level,cap])&&set(limit.yes[0],level,cap)&&
        branch(dec,['<',level,cost],1)&&set(dec.yes[0],level,0n)&&
        set(dec.no[0],level,['-',level,cost])&&set(next,i,['-',i,1n]));
      const bound=cap-cost;
      need((k+cost)*count+m+bound<=MAX);
      lines.push('const int64_t initial = uint32_t('+input(first).id+') % '+m+'u;',
        'const int64_t shift = int64_t(uint32_t('+input(second).id+') % '+k+'u) - '+lit(cost)+';',
        'auto clampStep = [](int64_t x) { return x < 0 ? 0 : x > '+lit(bound)+' ? '+lit(bound)+' : x; };');
      return finish('clampStep(clampStep(initial + shift) + '+lit(count-1n)+' * shift)');
    }
    if(a.e.k==='binary'&&a.e.op==='%'){
      // (y mod m - x mod m) mod m. Bias by an integral number of periods
      // before subtracting. This needs only one unsigned remainder.
      const left=a.e.a.name,right=b.e?.a?.name,m=small(a.e.b.v);
      const x=local(a,['%',left,m]),y=local(b,['%',right,m]);
      need(m>0n&&body.length===4&&branch(c,['<',y,x])&&
        ret(c.yes[0],['-',['+',m,y],x])&&ret(d,['-',y,x]));
      const u=input(left),v=input(right),bias=(u.hi+m-1n)/m*m;
      need(bias+v.hi<=U32);
      return finish('('+bias+'u + uint32_t('+v.id+') - uint32_t('+u.id+')) % '+m+'u');
    }
    if(a.e.k==='binary'&&a.e.op==='/'){
      // For even divisors the tie rounds up precisely when the quotient
      // is odd. Adding that bit to the remainder folds both conditions.
      const src=a.e.a.name,m=small(a.e.b.v),h=m/2n;
      const q=local(a,['/',src,m]),r=local(b,['%',src,m]),up=['+',q,1n];
      need(m>=2n&&m%2n===0n&&body.length===5&&branch(c,['>',r,h])&&ret(c.yes[0],up)&&
        branch(d,['and',['==',r,h],['==',['%',q,2n],1n]])&&ret(d.yes[0],up)&&ret(e,q));
      const arg=input(src).id;
      lines.push('const uint32_t quotient = uint32_t('+arg+') / '+m+'u;',
        'const uint32_t residue = uint32_t('+arg+') % '+m+'u;');
      return finish('quotient + (residue + (quotient & 1u) > '+h+'u)');
    }
    const v=input(n),x=local(a,n),word='uint32_t('+v.id+')';
    if(body.length===3&&b.k==='while'){
      // x = q*m + r and q+r are congruent modulo m-1. The update is
      // strictly decreasing above m-1 and preserves positivity.
      const k=small(b.e.b?.v);
      need(k>0n&&loop(b,['>',x,k],1)&&ret(c,x)&&
        set(b.body[0],x,['+',['/',x,k+1n],['%',x,k+1n]]));
      return finish((v.lo===0n?word+' == 0 ? 0u : ':'')+'1u + ('+word+' - 1u) % '+k+'u');
    }
    need(body.length===4||body.length===5);
    if(loop(c,['>',x,0n],2)){
      const acc=local(b,0n),[update,advance]=c.body,m=small(advance.e?.b?.v);
      need(m>=2n&&m<=32n&&set(advance,x,['/',x,m])&&
        set(update,acc,['+',['*',acc,m],['%',x,m]]));
      const compare=body.length===5;
      need(compare?branch(d,['==',acc,n])&&ret(d.yes[0],1n)&&ret(e,0n):ret(d,acc));
      // Split at a power of the radix. Pad the low part to full width
      // only when there is a higher digit. The high part is never padded.
      let size=m;
      while(size*m<=1024n)size*=m;
      need(v.hi<=size*size+size-1n);
      if(compare){
        const bit=require('./wordselect.js').palindrome(word,m,v.hi,lines);
        if(bit)return finish(bit);
      }
      require('./wordselect.js').reverse(word,m,size,lines);
      return finish(compare?'reversed == '+word:'reversed');
    }
    // x' = floor(((m-1)*x + target)/m). With delta = target-x this
    // gives delta' = delta-floor(delta/m). Both stay between the endpoints.
    const steps=small(b.e?.v),counter=local(b,steps);
    need(steps>1n&&steps<=64n&&body.length===4&&loop(c,['>',counter,0n],2)&&
      set(c.body[1],counter,['-',counter,1n])&&ret(d,x));
    const adjust=c.body[0],m=small(adjust.e?.b?.v),target=adjust.e?.a?.b?.name;
    need(m>=2n&&(m&(m-1n))===0n&&set(adjust,x,['/',['+',['*',m-1n,x],target],m]));
    const t=input(target),type=t.hi<=2147483647n&&v.hi<=2147483647n?'int32_t':'int64_t';
    // GCC and Clang implement arithmetic signed right shifts.
    lines.push(type+' delta = '+t.id+' - '+v.id+';',
      'for (unsigned i = 0; i < '+steps+'u; ++i) delta -= delta >> '+(m.toString(2).length-1)+';');
    return finish(t.id+' - delta');
  }catch(err){
    if(err===skip)return false;
    throw err;
  }
};

// Express a continuous piecewise affine function as a sum of capped
// linear terms. The coefficient of min(x, cut) is the slope lost at cut.
function piecewise(body,input,finish,lit){
  const n=body[0].e.a?.name,v=input(n);
  let nodes=0;
  function affine(e){
    need(++nodes<=128&&plain(e));
    if(matches(e,n))return [1n,0n];
    if(e.k==='num')return [0n,small(e.v)];
    need(e.k==='binary'&&['+','-','*'].includes(e.op));
    const [a,b]=affine(e.a),[c,d]=affine(e.b);
    if(e.op==='*'){need((!a||!c)&&b>=-MAX&&b<=MAX&&d>=-MAX&&d<=MAX);return [a*d+b*c,b*d]}
    return e.op==='+'?[a+c,b+d]:[a-c,b-d];
  }
  const pieces=body.map((s,i)=>{
    let cut=v.hi;
    if(i<body.length-1){
      cut=small(s.e?.b?.v);
      need(branch(s,['<=',n,cut]));
      s=s.yes[0];
    }
    need(plain(s)&&s.k==='return');
    const [slope,base]=affine(s.e);
    need(slope>=0n&&slope<=MAX&&base>=0n&&slope*cut+base<=MAX);
    return {cut,slope,base};
  });
  // A continuous chain with nonincreasing nonnegative slopes is a
  // nonnegative sum of capped terms. Its value at the upper input bound
  // therefore bounds every term and every partial sum. The continuity
  // checks below run before any code is emitted.
  const last=pieces.at(-1);
  const narrow=last.base+last.slope*v.hi<=U32&&pieces.every(p=>p.slope<=U32);
  const constant=narrow?x=>x+'u':lit,word=narrow?'uint32_t('+v.id+')':v.id;
  const terms=[constant(pieces[0].base)];
  for(let i=1;i<pieces.length;i++){
    const a=pieces[i-1],b=pieces[i],loss=a.slope-b.slope;
    need(a.cut<b.cut&&loss>=0n&&b.base===a.base+loss*a.cut);
    if(loss)terms.push(constant(loss)+' * ('+word+' < '+constant(a.cut)+' ? '+word+' : '+constant(a.cut)+')');
  }
  terms.push(constant(last.slope)+' * '+word);
  return finish(terms.join(' + '));
}

// Two intervals whose starts are residues and lengths are the matching
// quotients. The empty first interval admits an early zero before division.
// Match the whole body, including stores, so the exit cannot hide a check.
module.exports.spanRadix=function spanRadix(fn,bounds){
  if(fn.body.length!==8||fn.params.length!==2||!unrestricted(fn)||fn.service||
     fn.fields||fn.maybe||fn.externalIO||fn.deep||fn.requires.length||
     fn.params.some(p=>!plain(p)||p.type!=='int'||p.nonzero))return;
  const [a,b,c,d,e,f,g,h]=fn.body;
  const [u,v]=fn.params.map(p=>p.name),m=a.e?.b?.v;
  const [[lo,hi],[lo2,hi2]]=fn.params.map(bounds);
  if(typeof m!=='bigint'||m<2n||lo<0n||lo>=m||m>hi||hi>U32||
     lo2<0n||lo2>hi2||hi2>U32)return;
  if(![a,b,c,d].every(s=>unrestricted(s)&&s.k==='var'))return;
  const [x,y,left,right]=[a,b,c,d].map(s=>s.name);
  if(new Set([u,v,x,y,left,right]).size!==6)return;
  const end=['+',y,['/',v,m]];
  if(matches(a.e,['%',u,m])&&matches(b.e,['%',v,m])&&
     matches(c.e,x)&&matches(d.e,['+',x,['/',u,m]])&&
     branch(e,['>',y,left])&&set(e.yes[0],left,y)&&
     branch(f,['<',end,right])&&set(f.yes[0],right,end)&&
     branch(g,['>',right,left])&&ret(g.yes[0],['-',right,left])&&ret(h,0n))return m;
};

// Write x = q*m + r and e = c*m - W. The guard proves x*e < W.
// Then m*(x*c) = q*m*W + r*W + x*e, with r*W + x*e < m*W.
// Thus high32(x*c) is q and high32(low32(x*c)*m) is r.
// Both products fit in 64 bits. Keep q and r in the high dwords
// of each pair, using halfwords 2 and 6 for the endpoint arithmetic.
module.exports.spanLanes=function spanLanes(m,hi,params,line){
  if(!m||m>32768n||hi/m>32767n)return false;
  const W=1n<<32n,c=(W+m-1n)/m;
  if(hi*(c*m-W)>=W)return false;
  line('#if defined(__x86_64__) && ((defined(__clang__) && defined(__AVX512VNNI__) && defined(__AVX512VL__)) || (!defined(__clang__) && __GNUC__ >= 12 && defined(__SSE4_1__)))');
  line('using SpanPair = unsigned long long __attribute__((vector_size(16)));');
  line('using SpanWords = int __attribute__((vector_size(16)));');
  line('using SpanShorts = unsigned short __attribute__((vector_size(16)));');
  line('const SpanPair spanInputs = (SpanPair)SpanWords{int('+params[0]+'),0,int('+params[1]+'),0};');
  // GCC may expand a general 64-bit vector product into three multiplies.
  // The two low dwords contain the entire operands on both sides.
  line('#if defined(__clang__)');
  line('const SpanPair spanProducts = spanInputs * '+c+'ULL;');
  line('#else');
  line('const SpanPair spanFactors = {'+c+'ULL,'+c+'ULL};');
  line('const SpanPair spanProducts = (SpanPair)__builtin_ia32_pmuludq128((SpanWords)spanInputs,(SpanWords)spanFactors);');
  line('#endif');
  line('const SpanWords spanScale = {'+m+',0,'+m+',0};');
  line('const SpanShorts starts = (SpanShorts)__builtin_ia32_pmuludq128((SpanWords)spanProducts,spanScale);');
  line('const SpanShorts ends = starts + (SpanShorts)spanProducts;');
  line('const auto otherStarts = __builtin_shufflevector(starts,starts,4,5,6,7,0,1,2,3);');
  line('const auto otherEnds = __builtin_shufflevector(ends,ends,4,5,6,7,0,1,2,3);');
  line('#if defined(__clang__)');
  line('const auto left = __builtin_elementwise_max(starts,otherStarts);');
  line('const auto right = __builtin_elementwise_min(ends,otherEnds);');
  line('const int64_t foldResult = __builtin_elementwise_sub_sat(right,left)[2];');
  line('#else');
  // The GCC builtins take signed vector types but operate on unsigned
  // halfwords. Keep addition unsigned because the unused lanes may wrap.
  line('using SpanBits = short __attribute__((vector_size(16)));');
  line('const auto left = __builtin_ia32_pmaxuw128((SpanBits)starts,(SpanBits)otherStarts);');
  line('const auto right = __builtin_ia32_pminuw128((SpanBits)ends,(SpanBits)otherEnds);');
  line('const int64_t foldResult = uint16_t(__builtin_ia32_psubusw128(right,left)[2]);');
  line('#endif');
  line('#else');
  return true;
};
