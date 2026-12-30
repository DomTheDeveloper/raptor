'use strict';
const experimental=require('./experiments.js');
// Closed forms for two-variable, finite scalar folds. Only accept an entire
// loop with plain integer operations. The fast path retains its input checks.
module.exports=function fold(fn,env,emit,columns=false){
  if(fn.service||fn.fields||fn.body.length!==4)return false;
  const [input,acc,loop,ret]=fn.body;
  const plain=s=>s.k==='var'&&s.type==='int'&&!s.nonzero&&!s.num&&
    (s.declaration==='int'||(s.domain&&s.domain[0]<=0n&&s.domain[1]>=0n));
  const num=(e,v)=>e?.k==='num'&&e.v===v;
  const ref=(e,n)=>e?.k==='name'&&e.name===n;
  const op=(e,k)=>e?.k==='binary'&&e.op===k;
  const special=e=>e&&(e.flow||e.num||e.wraps||e.within||e.fit||e.check||special(e.a)||special(e.b));
  if(!plain(input)||!plain(acc)||input.name===acc.name||!num(acc.e,0n)||
     loop.k!=='while'||!op(loop.e,'>')||!ref(loop.e.a,input.name)||!num(loop.e.b,0n)||
     loop.body.length!==2||ret.k!=='return'||!ref(ret.e,acc.name))return false;
  const [update,advance]=loop.body;
  if(update.k!=='set'||update.name!==acc.name||advance.k!=='set'||advance.name!==input.name||
     !op(update.e,'+')||!ref(advance.e.a,input.name)||
     [input.e,acc.e,loop.e,update.e,advance.e,ret.e].some(special))return false;
  const mod=op(input.e,'%')&&input.e.b.k==='num'&&input.e.b.v>0n?input.e.b.v:null;
  const arg=mod?input.e.a:input.e;
  if(arg.k!=='name'||!fn.params.some(p=>p.type==='int'&&!p.num&&p.name===arg.name))return false;
  const value=env.get(arg.name);
  if(!value||value.lo<0n||value.hi>4294967295n||mod>4294967295n)return false;
  const bound=mod&&mod<=value.hi?mod-1n:value.hi;
  const n='foldN',lhs=update.e.a,rhs=update.e.b;
  const x=e=>ref(e,input.name);
  let code,table;
  if(op(advance.e,'-')&&num(advance.e.b,1n)&&ref(lhs,acc.name)&&bound<=1000000n){
    // At 10^6 the largest numerator is below 2^61.
    if(x(rhs))code='foldN * (foldN + 1) / 2';
    else if(op(rhs,'*')&&x(rhs.a)&&x(rhs.b))code='foldN * (foldN + 1) * (2 * foldN + 1) / 6';
  }else if(op(advance.e,'/')&&advance.e.b.k==='num'&&op(rhs,'%')&&x(rhs.a)){
    const base=advance.e.b.v;
    if(base<2n||base>16n||!num(rhs.b,base))return false;
    const powers=[];
    for(let d=1n;d<=bound;d*=base)powers.push(d);
    if(ref(lhs,acc.name)){
      if(base===2n)code='__builtin_popcount(uint32_t(foldN))';
      else if(!columns&&powers.length>=6&&powers.length<=10){
        // Summation ignores zero padding. Share one L1-sized table across
        // chunks, including the possibly shorter most significant one.
        const budget=1024n;
        let size=base;
        while(size*base<=budget)size*=base;
        // Low chunks need a power of the base for zero padding. The last
        // quotient needs no padding, so use any remaining table capacity
        // to index it directly, even when it is just above a chunk.
        const sums=[0],parts=[];
        let place=1n;
        while(bound/place>=(experimental.digits?budget:size)){
          parts.push('digits[(uint32_t(foldN) / '+place+'u) % '+size+'u]');
          place*=size;
        }
        const last=bound/place;
        parts.push(experimental.digits ? 'digits[uint32_t(foldN) / '+place+'u]' :
          'digits[(uint32_t(foldN) / '+place+'u) % '+size+'u]');
        const entries=Math.max(Number(size),Number(last)+1);
        for(let i=1;i<entries;i++)
          sums.push(sums[Math.floor(i/Number(base))]+i%Number(base));
        table='static constexpr uint8_t digits[] = {'+sums.join(',')+'};';
        code=parts.join(' + ');
      }
      else if(powers.length<=10){
        // Sum of digits = n - (b-1) times the sum of the nontrivial quotients.
        const qs=powers.slice(1).map(d=>'uint32_t('+n+') / '+d+'u');
        code=qs.length?n+' - '+(base-1n)+'u * ('+qs.join(' + ')+')':n;
      }
    }else if(op(lhs,'*')&&ref(lhs.a,acc.name)&&num(lhs.b,base)&&powers.length<=10){
      // Compute the digits independently, then remove only the padding
      // introduced above the most significant digit. All intermediates
      // have at most ten base-16 digits in this specialization.
      if(!powers.length)code='0';
      else{
        // Swap adjacent digits with a bounded two-digit alphabet.
        // Pad to an even width, independent of the input's actual length.
        const pair=base*base;
        const swap=Array.from({length:Number(pair)},(_,j)=>BigInt(j)%base*base+BigInt(j)/base);
        const width=powers.length+(powers.length%2);
        const terms=[];
        for(let i=0;i<width;i+=2){
          const place=base**BigInt(width-2-i);
          terms.push('swapDigits[(uint32_t(foldN) / '+powers[i]+'u) % '+pair+'u] * '+place+'ULL');
        }
        const strip=powers.slice(1).map((d,i)=>'foldN < '+d+'u ? padded / '+(base**BigInt(width-i-1))+'ULL : ');
        code=['static constexpr uint8_t swapDigits[] = {'+swap.join(',')+'};',
          'const uint64_t padded = '+terms.join(' + ')+';',
          'const uint64_t reversed = '+strip.join('')+'padded / '+(width===powers.length?1n:base)+'u;'];
      }
    }
  }
  if(!code)return false;
  // The input variable decreases to zero. Every accumulator update is
  // nondecreasing, so checking its final value covers intermediate stores.
  if(input.domain&&bound>input.domain[1])return false;
  const dividend='uint32_t('+value.id+')';
  const original='const uint64_t foldN = '+dividend+(mod?' % '+mod+'u':'')+';';
  let exact;
  if(mod&&mod<=value.hi&&(mod&(mod-1n))!==0n){
    // m=ceil(2^k/d).  For 0<=x<=hi, x*m/2^k exceeds x/d by
    // less than 1/d, the minimum distance to the next integer.
    // The bounded 32-bit input and multiplier fit a 64-bit product.
    for(let k=1n;k<=32n;k++){
      const scale=1n<<k,m=(scale+mod-1n)/mod;
      if((m*mod-scale)*value.hi>=scale)continue;
      exact='const uint64_t foldN = '+dividend+' - (('+dividend+' * '+m+'ULL) >> '+k+') * '+mod+'ULL;';
      break;
    }
  }
  if(exact){
    emit('#if defined(__clang__) && defined(__x86_64__)');
    emit(exact);
    emit('#else');
    emit(original);
    emit('#endif');
  }else emit(original);
  if(table)emit(table);
  if(Array.isArray(code)){
    code.forEach(emit);
    code='reversed';
  }
  emit('const int64_t foldResult = int64_t('+code+');');
  if(acc.domain&&acc.domain[1]<9223372036854775807n)emit('if (foldResult > '+acc.domain[1]+'LL) return false;');
  return true;
};
