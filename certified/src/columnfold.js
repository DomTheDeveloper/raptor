'use strict';
// Recover branchless arithmetic from a complete residue table.
// All candidate parameters come from the values. Validate every cell before
// emitting anything. The table pass established that the source is m-periodic.

// Select one of two divisibility masks. Each divisor divides m.
function selector(x,m,ys){
  const a=BigInt(ys.findIndex((y,i)=>i>0&&y===1n)),b=m&-m,t=m/b;
  if(a<=0n||a>=b||(a&(a-1n))!==0n||
     !ys.every((y,i)=>y===(BigInt(i)%(BigInt(i)%t?a:b)===0n?1n:0n)))return null;
  return '('+x+' & ('+x+' % '+t+'u ? '+(a-1n)+'u : '+(b-1n)+'u)) == 0';
}

module.exports=function columnFold(v,m,ys,line){
  const W=1n<<32n;
  if(v.lo<0n||v.hi>=W||m<2n||m>16384n||BigInt(ys.length)!==m||ys[0]!==0n&&ys[0]!==1n)return false;
  const x='uint32_t('+v.id+')';
  const matches=f=>ys.every((y,i)=>y===f(BigInt(i)));

  if(ys[0]===1n){
    const test=selector(x,m,ys);
    if(!test)return false;
    line('const uint32_t foldResult = '+test+';');
    return true;
  }

  const k=ys[1];
  if(k<0n||k>=W)return false;
  // A triangular wave folds distance to the nearest multiple of m.
  // For c=ceil(kW/m), floor(x*c*m/W)=x*k when the error is below 1.
  // Wrapping the first product at W then recovers (x*k)%m.
  if(k>0n&&2n*k<=m&&matches(i=>{const r=i*k%m;return r<m-r?r:m-r})){
    const c=(k*W+m-1n)/m;
    if(v.hi*(c*m-k*W)>=W)return false;
    line('const uint32_t phase = uint32_t(uint64_t(uint32_t('+x+' * '+c+'u)) * '+m+'u >> 32);');
    line('const uint32_t foldResult = std::min(phase, '+m+'u - phase);');
    return true;
  }

  // Infer a linear ramp with two nested floor corrections from the
  // first departures from the simpler models. Keep products in range.
  const d=BigInt(ys.findIndex((y,i)=>y!==BigInt(i)*k));
  if(d<2n)return false;
  const e=BigInt(ys.findIndex((y,i)=>y!==BigInt(i)*k+BigInt(i)/d));
  const slope=k*d+1n;
  if(e<=d||slope*(m-1n)>=W||!matches(i=>i*slope/d-i/e+i/e/d))return false;
  // For divisor D, multiply by ceil(2^s/D) and shift only if the
  // rounding error stays below 1/D over the entire input interval.
  const c=(W+m-1n)/m;
  const rem=v.hi*(c*m-W)<W?x+' - uint32_t(uint64_t('+x+') * '+c+'u >> 32) * '+m+'u':x+' % '+m+'u';
  let quotient='phase / '+e+'u';
  for(let s=1n;s<32n;s++){
    const scale=1n<<s,h=(scale+e-1n)/e;
    if((m-1n)*(h*e-scale)<scale&&(m-1n)*h<W){
      quotient='phase * '+h+'u >> '+s;
      break;
    }
  }
  line('const uint32_t phase = '+rem+';');
  line('const uint32_t correction = '+quotient+';');
  line('const uint32_t foldResult = phase * '+slope+'u / '+d+'u - correction + correction / '+d+'u;');
  return true;
};

// A two-axis table with two distinct rows can sometimes use a single
// word per row. The high axis chooses the word, the low axis a field
// within it. bucketAxis proves the field numbering for the input range.
module.exports.rows=function rows([low,high],table,bucketAxis,line){
  if(low.mod>32n||high.input.hi>=1n<<32n)return false;
  const bucket=bucketAxis(low);
  if(!bucket)return false;
  const bits=32n/bucket.size,mask=(1n<<bits)-1n;
  const base=table.reduce((a,b)=>a<b?a:b);
  if(base<0n||table.some(v=>v>4294967295n||v-base>mask))return false;
  const words=[];
  for(let i=0;i<table.length;){
    let word=0n;
    for(const slot of bucket.slots)word|=(table[i++]-base)<<(BigInt(slot)*bits);
    words.push(word);
  }
  if(new Set(words).size!==2)return false;
  const other=words.find(w=>w!==words[0]);
  const test=selector('uint32_t('+high.input.id+')',high.mod,words.map(w=>w===words[0]?1n:0n));
  if(!test)return false;
  // Keep the five highest product bits and round down to a field
  // boundary. Both the field width and the bucket count are powers of two.
  line('const uint32_t shift = (uint32_t(uint32_t('+low.input.id+') * '+bucket.c+'u) >> 27) & '+(32n-bits)+'u;');
  line('const uint32_t row = '+test+' ? '+words[0]+'u : '+other+'u;');
  line('const uint32_t foldResult = '+base+'u + ((row >> shift) & '+mask+'u);');
  return true;
};
