'use strict';
// AVX2 uses a 32-bit mask per load. Reuse the classifier whose truth
// table was checked by classify.js. No extra assumptions about alignment.
module.exports = function avx2(c) {
  const pre = '#elif defined(RAPTOR_AVX2) && defined(__AVX2__) && defined(__x86_64__) && defined(__POPCNT__)\n';
  if (!c) return pre + `
    const __m256i zero=_mm256_setzero_si256();
    __m256i acc=zero;
    for (; n-i>=128; i+=128) {
        ${[0,32,64,96].map((off,j)=>'__m256i s'+j+'=_mm256_sad_epu8(_mm256_loadu_si256((const __m256i_u *)(p+i+'+off+')),zero);').join('\n        ')}
        acc=_mm256_add_epi64(acc,_mm256_add_epi64(_mm256_add_epi64(s0,s1),_mm256_add_epi64(s2,s3)));
    }
    for (; n-i>=32; i+=32) {
        __m256i v=_mm256_loadu_si256((const __m256i_u *)(p+i));
        acc=_mm256_add_epi64(acc,_mm256_sad_epu8(v,zero));
    }
    __m128i pair=_mm_add_epi64(_mm256_castsi256_si128(acc),_mm256_extracti128_si256(acc,1));
    if (n-i>=16) {
        __m128i v=_mm_loadu_si128((const __m128i_u *)(p+i));
        pair=_mm_add_epi64(pair,_mm_sad_epu8(v,_mm_setzero_si128()));
        i+=16;
    }
    if (i && i<n) {
        __m128i v=_mm_loadu_si128((const __m128i_u *)(p+(n-16)));
        __m128i rank=_mm_setr_epi8(15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0);
        __m128i valid=_mm_cmpgt_epi8(_mm_set1_epi8((char)(n-i)),rank);
        pair=_mm_add_epi64(pair,_mm_sad_epu8(_mm_and_si128(v,valid),_mm_setzero_si128()));
    }
    uint64_t sum=(uint64_t)_mm_cvtsi128_si64(pair)+(uint64_t)_mm_extract_epi64(pair,1);
    if (n<16) for (; i<n; ++i) sum+=p[i];`;
  const {start,k,hi,lo}=c.params;
  let init='', predicate, invert=false;
  const splat=n=>'_mm256_set1_epi8((char)'+n+')';
  if (c.kind==='interval' || c.kind==='fold') {
    const v=c.kind==='fold'?'_mm256_or_si256(v,'+splat(32)+')':'v';
    // Signed comparison of the biased difference implements unsigned < k.
    const diff='_mm256_add_epi8('+v+','+splat(128-start)+')';
    predicate=k===1?'_mm256_cmpeq_epi8('+v+','+splat(start)+')':
      start===128 && k===128?v:'_mm256_cmpgt_epi8('+splat(k-128)+','+diff+')';
  } else if (c.kind==='nibble') {
    const table=xs=>'_mm256_broadcastsi128_si256(_mm_setr_epi8('+
      xs.map(x=>x<128?x:x-256).join(',')+'))';
    // PSHUFB zeroes bytes with bit 7 set. This rejects non-ASCII
    // directly if all accepted bytes are ASCII. For distinct low nibbles,
    // check membership with just one shuffle and an equality comparison.
    const all=Array.from({length:256},(_,x)=>x);
    const accepts=x=>!!(hi[x>>4]&lo[x&15]);
    const ascii=!all.some(x=>x>=128 && accepts(x));
    const lookup=lo.map((_,i)=>i^1);
    for(const x of all)if(accepts(x))lookup[x&15]=x;
    if(ascii && all.every(x=>accepts(x)===((x>=128?0:lookup[x&15])===x))){
      init='const __m256i values='+table(lookup)+';';
      predicate='_mm256_cmpeq_epi8(v,_mm256_shuffle_epi8(values,v))';
    }else{
      init='const __m256i lows='+table(lo)+', highs='+table(hi)+', nib='+splat(15)+';';
      const low='_mm256_shuffle_epi8(lows,'+(ascii?'v':'_mm256_and_si256(v,nib)')+')';
      const high='_mm256_shuffle_epi8(highs,_mm256_and_si256(_mm256_srli_epi16(v,4),nib))';
      predicate='_mm256_cmpeq_epi8(_mm256_and_si256('+low+','+high+'),_mm256_setzero_si256())';
      invert=true;
    }
  } else return ''; // constants and arbitrary sets retain the generic loop
  const classify=`uint32_t mask=${invert?'~':''}(uint32_t)_mm256_movemask_epi8(${predicate});`;
  const lane=(offset,shift='0')=>`{
        __m256i v=_mm256_loadu_si256((const __m256i_u *)(p+${offset}));
        ${classify}
        sum+=(uint64_t)__builtin_popcount(mask >> (${shift}));
    }`;
  // Up to 255 comparisons per accumulator. Each true byte is 0xff,
  // so subtraction increments it by exactly one without wrapping. Reduce
  // with unsigned sums of absolute differences before starting a new block.
  const flag=predicate==='v'?'_mm256_cmpgt_epi8(_mm256_setzero_si256(),v)':predicate;
  const bulk=c.kind!=='interval'?'':`
    if (n>=512) {
        __m256i z=_mm256_setzero_si256(), total=z;
        unsigned peel=(unsigned)(-(uintptr_t)p & 31);
        if (peel) {
            __m256i v=_mm256_loadu_si256((const __m256i_u *)p);
            ${classify}
            sum+=__builtin_popcount(mask & ((1u<<peel)-1));
            i+=peel;
        }
        while (n-i>=256) {
            size_t groups=(n-i)/128;
            if (groups>255) groups=255;
            size_t end=i+groups*128;
            __m256i c0=z,c1=z,c2=z,c3=z;
            do {
                ${[0,1,2,3].map(j=>`{
                    __m256i v=_mm256_load_si256((const __m256i *)(p+i+${j*32}));
                    c${j}=_mm256_sub_epi8(c${j},${flag});
                }`).join('\n                ')}
                i+=128;
            } while(i<end);
            __m256i a=_mm256_add_epi64(_mm256_sad_epu8(c0,z),_mm256_sad_epu8(c1,z));
            __m256i b=_mm256_add_epi64(_mm256_sad_epu8(c2,z),_mm256_sad_epu8(c3,z));
            total=_mm256_add_epi64(total,_mm256_add_epi64(a,b));
        }
        __m128i halves=_mm_add_epi64(_mm256_castsi256_si128(total),_mm256_extracti128_si256(total,1));
        sum+=(uint64_t)_mm_cvtsi128_si64(halves)+(uint64_t)_mm_extract_epi64(halves,1);
    }`;
  // If fewer than 32 bytes remain, align the last load to the end of
  // the buffer and discard the already counted low lanes. Shift is 1..31.
  return pre + `
    ${init}
    uint64_t sum=0;
    ${bulk}
    for (; n-i>=128; i+=128) {
        ${[0,32,64,96].map(j=>lane('i+'+j)).join('\n        ')}
    }
    for (; n-i>=32; i+=32) ${lane('i')}
    if (i && i<n) ${lane('(n-32)','32-(n-i)')}
    else if (n>=16 && n<32) {
        // Keep the first 16 lanes and the last n-16. Both loads stay
        // inside the slice, even if it touches a guard page at either end.
        __m128i first=_mm_loadu_si128((const __m128i_u *)p);
        __m128i last=_mm_loadu_si128((const __m128i_u *)(p+(n-16)));
        __m256i v=_mm256_set_m128i(last,first);
        ${classify}
        uint32_t valid=0xffffu | (0xffff0000u << (32-n));
        sum=(uint64_t)__builtin_popcount(mask & valid);
    }
    else if (n<16) for (; i<n; ++i) sum+=${c.scalar};`;
};
