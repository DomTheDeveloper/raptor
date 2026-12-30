'use strict';

// Table layouts for scalar loops. A table is computed from the operator and
// radix alone. The caller has already checked the parameter ranges and requires.
// See proofs/selection/WordSelect.lean.
const bound=128;
let gcdTable;
function divisors(){
  if(gcdTable)return gcdTable;
  // Row d is indexed by r < d. gcd(d,r) = gcd(r,d%r), so each
  // nontrivial entry references a strictly earlier row.
  const cells=new Uint8Array(bound*bound);
  for(let d=1;d<bound;d++){
    cells[d*bound]=d;
    for(let r=1;r<d;r++)cells[d*bound+r]=cells[r*bound+d%r];
  }
  return gcdTable=cells.join(',');
}

// The remainder and its complement have the same common divisors with
// the divisor. Keep the smaller one, then finish the short suffix in one
// lookup. Zero divisors, including (0,0), never reach a remainder.
function euclid(left,right,product,lines){
  const a='uint32_t('+left.id+')',b='uint32_t('+right.id+')';
  lines.push('uint32_t remX = '+a+' > '+b+' ? '+a+' : '+b+';',
    'uint32_t remY = '+a+' > '+b+' ? '+b+' : '+a+';',
    'if (remX != remY) {',
    '    static constexpr uint8_t smallGcd[] = {'+divisors()+'};',
    '    while (remY) {',
    '        const uint32_t r = remX % remY;',
    '        if (remY < '+bound+'u) {',
    '            remX = smallGcd[remY * '+bound+'u + r];',
    '            break;',
    '        }',
    '        remX = remY;',
    '        remY = r < remX - r ? r : remX - r;',
    '    }',
    '}');
  return product?'remX ? int64_t('+a+' / remX) * '+b+' : 0':'remX';
}

// For a power S of the radix, 0 <= n < S*(S+1) yields high <= S.
// digits[0..S) includes padding, digits[S..2*S] stops at the leading
// digit. Only the final (highest nonempty) group omits leading zeros.
// With an empty high group the reverse scale is one and its value zero.
// Map a residue r modulo d into bucket floor(B*r/d), B a power
// of two with B >= d. For P=2^k, C=ceil(P/d), e=C*d-P, the
// extra term in x*C*B/P is x*e*B/(P*d). Less than 1/d leaves
// both integer quotient and bucket unchanged, including exact boundaries.
function addressing(top,d,B,k){
  const P=1n<<k,C=(P+d-1n)/d;
  if(top*(C*d-P)*B>=P||top*C>=1n<<64n)return null;
  return C;
}
function chunks(word,base,size,countBits,lines,top=0n,spread=false){
  const values=[],factors=[];
  for(let i=0n;i<=size;i++){
    let v=0n,factor=1n;
    for(let q=i;q;q/=base){
      const digit=q%base;
      const offset=spread?32n*digit/base:countBits*digit;
      v=countBits?v+(1n<<offset):v*base+digit;
      factor*=base;
    }
    values.push(v);
    factors.push(factor);
  }
  const full=values.slice(0,-1).map((v,i)=>{
    let scale=size/factors[i];
    if(!countBits)return v*scale;
    while(scale>1n){v++;scale/=base} // Zero occupies the least significant field.
    return v;
  });
  if(countBits && (size&(size-1n))){
    const b=BigInt(size.toString(2).length), B=1n<<b;
    for(let k=32n;k<64n;k++){
      const C=addressing(top,size,B,k);
      if(!C)continue;
      const padded=Array(Number(B)).fill(0n);
      full.forEach((v,i)=>{padded[Number(BigInt(i)*B/size)]=v});
      lines.push('static constexpr uint32_t digitParts[] = {'+padded.concat(values).join(',')+'};',
        'const uint64_t chunkProduct = uint64_t('+word+') * '+C+'ULL;',
        'const uint32_t high = uint32_t(chunkProduct >> '+k+');',
        'const uint32_t low = uint32_t(chunkProduct >> '+(k-b)+') & '+(B-1n)+'u;',
        'const uint32_t lower = digitParts[high ? low : '+B+'u + '+word+'];',
        'const uint32_t upper = digitParts['+B+'u + high];');
      return;
    }
  }
  lines.push('const uint32_t high = '+word+' / '+size+'u, low = '+word+' % '+size+'u;');
  const both=full.concat(values);
  if(countBits){
    lines.push('static constexpr uint32_t digitParts[] = {'+both.join(',')+'};',
      'const uint32_t lower = high ? digitParts[low] : digitParts[low + '+size+'u];',
      'const uint32_t upper = digitParts[high + '+size+'u];');
  }else{
    // Pair a digit group with its multiplier so the high lookup uses
    // one address. Padded entries only occur in the low position.
    const rows=both.map((v,i)=>'{'+v+','+(factors[i-full.length]??0n)+'}');
    lines.push('static constexpr struct { uint16_t value, scale; } digitParts[] = {'+rows.join(',')+'};',
      'const auto upper = digitParts[high + '+size+'u];',
      'const uint32_t lower = digitParts[low + (high ? 0u : '+size+'u)].value;',
      'const uint32_t reversed = lower * upper.scale + upper.value;');
  }
}

const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&!x.act&&!x.path;
const free=x=>plain(x)&&x.type==='int'&&x.declaration==='int'&&!x.domain&&
  !x.nonzero&&x.floor==null&&x.ceiling==null&&x.low==null&&x.high==null;
const local=x=>free(x)&&x.k==='var';
const op=(e,k)=>plain(e)&&e.k==='binary'&&e.op===k;
const ref=(e,n)=>plain(e)&&e.k==='name'&&e.name===n;
const num=(e,n)=>plain(e)&&e.k==='num'&&e.v===n;
const set=(s,n)=>plain(s)&&s.k==='set'&&s.name===n;

// Count occurrences of a selected digit. Store all counts together,
// using enough bits per field that adding both groups cannot carry into
// any other field, even when every digit is the same.
module.exports=function wordselect(fn,env,line){
  const [x,s,d,loop,ret]=fn.body;
  if(fn.body.length!==5||!free(fn)||fn.resources||fn.deep||fn.externalIO||fn.service||
      fn.fields||fn.maybe||fn.params.some(p=>!plain(p)||p.type!=='int')||
      !local(x)||!local(s)||!local(d)||new Set([x.name,s.name,d.name]).size!==3||
      [x,s,d].some(v=>env.has(v.name))||!num(s.e,0n)||!op(d.e,'%')||
      !plain(loop)||loop.k!=='while'||!op(loop.e,'>')||!ref(loop.e.a,x.name)||
      !num(loop.e.b,0n)||loop.body.length!==2||!plain(ret)||ret.k!=='return'||
      !ref(ret.e,s.name))return false;
  function input(e){
    const value=plain(e)&&e.k==='name'&&env.get(e.name);
    return value&&value.lo>=0n&&value.lo<=value.hi&&value.hi<=0xffffffffn?value:null;
  }
  const n=input(x.e),key=input(d.e.a),m=d.e.b.v,[branch,step]=loop.body;
  if(!n||!key||typeof m!=='bigint'||m<2n||m>16n||!num(d.e.b,m)||
      !plain(branch)||branch.k!=='if'||branch.yes.length!==1||branch.no.length||
      !op(branch.e,'==')||!ref(branch.e.b,d.name)||!op(branch.e.a,'%')||
      !ref(branch.e.a.a,x.name)||!num(branch.e.a.b,m)||!set(step,x.name)||
      !op(step.e,'/')||!ref(step.e.a,x.name)||!num(step.e.b,m))return false;
  const inc=branch.yes[0];
  if(!set(inc,s.name)||!op(inc.e,'+')||!ref(inc.e.a,s.name)||!num(inc.e.b,1n))return false;
  let size=m,width=1n;
  while(size*(size+1n)<=n.hi&&size*m<=1024n){size*=m;width++}
  const bits=BigInt((2n*width+1n).toString(2).length);
  if(n.hi<size||n.hi>=size*(size+1n)||bits*m>32n)return false;
  const lines=[];
  // Spread fields across all 32 positions. The minimum spacing is
  // floor(32/m) >= bits, so counts in adjacent fields never overlap.
  const C=addressing(key.hi,m,32n,32n);
  chunks('uint32_t('+n.id+')',m,size,bits,lines,n.hi,!!C);
  lines.forEach(line);
  if(C)line('const uint32_t digitShift = uint32_t(uint32_t('+key.id+') * '+C+'u) >> 27;');
  else line('const uint32_t digitShift = (uint32_t('+key.id+') % '+m+'u) * '+bits+'u;');
  line('const int64_t foldResult = ((lower + upper) >> digitShift) & '+((1n<<bits)-1n)+'u;');
  return true;
};
module.exports.euclid=euclid;
module.exports.reverse=(word,base,size,lines)=>chunks(word,base,size,0n,lines);

// Mirroring the high half of a numeral generates each palindrome once.
// Even lengths copy every high digit, odd lengths skip the central one.
// A final incomplete row is safe because the caller checks the input.
// At most 128 KiB of read-only storage, or decline the transformation.
module.exports.palindrome=function(word,base,top,lines){
  if(top>=(1n<<20n))return;
  const bits=Array(Number(top/64n)+1).fill(0n);
  bits[0]=1n;
  for(const odd of [true,false]){
    for(let prefix=1n; ;prefix++){
      let n=prefix;
      for(let q=odd?prefix/base:prefix;q;q/=base)n=n*base+q%base;
      if(n>top)break;
      bits[Number(n>>6n)]|=1n<<(n&63n);
    }
  }
  lines.push('static constexpr uint64_t digitParts[] = {'+
    bits.map(v=>v?v+'ULL':'0').join(',')+'};');
  return '(digitParts['+word+' >> 6] >> ('+word+' & 63u)) & 1u';
};
