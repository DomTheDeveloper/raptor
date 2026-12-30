'use strict';
// Recognize Boolean combinations of comparisons over one byte. Compute the
// truth table once and check every synthesized classifier over the full domain.
function classify(test, name) {
  function read(t) {
    if(t?.k==='logic' && ['and','or'].includes(t.op)) {
      const a=read(t.a), b=read(t.b);
      return {text:'('+a.text+' '+t.op+' '+b.text+')',
        run:t.op==='and'?x=>a.run(x)&&b.run(x):x=>a.run(x)||b.run(x)};
    }
    if(t?.k!=='binary'||t.a?.k!=='name'||t.a.name!==name||
       t.b?.k!=='num'||t.b.v<0n||t.b.v>255n)throw Error('expected a byte comparison');
    const c=Number(t.b.v), op=t.op;
    const run=({'==':x=>x===c,'!=':x=>x!==c,'<':x=>x<c,'<=':x=>x<=c,
      '>':x=>x>c,'>=':x=>x>=c})[op];
    if(!run)throw Error('unsupported predicate');
    return {text:name+' '+op+' '+c,run};
  }
  const {text,run}=read(test), all=Array.from({length:256},(_,i)=>i);
  function finish(kind,init,mask,scalar,check,params={}){
    if(!all.every(i=>!!check(i)===run(i)))throw Error('classifier mismatch');
    return {text,kind,init,mask,scalar,params,truth:()=>all.map(i=>Number(run(i)))};
  }
  const ones=all.filter(run), k=ones.length;
  if(!k||k===256)return finish('constant','',()=>k?'UINT64_MAX':'0',k?'1':'0',()=>k);
  // A circular interval represents a range or its complement in one compare.
  const start=ones.find(x=>!run((x+255)&255));
  const interval=x=>((x-start)&255)<k;
  const splat=v=>'_mm512_set1_epi8((char)'+v+')';
  if(ones.every(interval)){
    const mask=v=>k===1?'_mm512_cmpeq_epi8_mask('+v+','+splat(start)+')':
      start===128&&k===128?'_mm512_movepi8_mask('+v+')':
      start===0?'_mm512_cmplt_epu8_mask('+v+','+splat(k)+')':
      start+k===256?'_mm512_cmpge_epu8_mask('+v+','+splat(start)+')':
      '_mm512_cmplt_epu8_mask(_mm512_sub_epi8('+v+','+splat(start)+'),'+splat(k)+')';
    return finish('interval','',mask,'((uint8_t)(p[i]-'+start+') < '+k+')',interval,{start,k});
  }
  const scalar='('+ones.map(i=>'p[i]=='+i).join(' || ')+')';
  // Two case-paired ASCII intervals can use the same compare.
  if(ones.every(x=>run(x^32))){
    const base=ones[0]|32;
    const fold=x=>((x|32)-base&255)<k/2;
    if(all.every(x=>fold(x)===run(x)))
      return finish('fold','',v=>'_mm512_cmplt_epu8_mask(_mm512_sub_epi8(_mm512_or_si512('+v+','+splat(32)+'),'+splat(base)+'),'+splat(k/2)+')',scalar,fold,{start:base,k:k/2});
  }
  // Assign high nibbles with identical low-nibble sets the same bit.
  const rows=Array.from({length:16},(_,h)=>Array.from({length:16},(_,l)=>+run(16*h+l)).join(''));
  const sets=[...new Set(rows.filter(s=>s.includes('1')))];
  if(sets.length<=8){
    const hi=rows.map(s=>sets.includes(s)?1<<sets.indexOf(s):0);
    const lo=hi.map((_,l)=>sets.reduce((v,s,i)=>v|(+s[l]<<i),0));
    const table=xs=>'_mm512_broadcast_i32x4(_mm_setr_epi8('+xs.map(x=>x>=128?x-256:x).join(',')+'))';
    const init='const __m512i lows='+table(lo)+', highs='+table(hi)+', nib='+splat(15)+';';
    // Where the low 6 or 7 bits distinguish the accepted bytes,
    // one register permutation and an equality test suffice. Empty
    // buckets hold a byte guaranteed to hash to a different bucket.
    let lookup;
    for(const width of [64,128]){
      if(new Set(ones.map(x=>x%width)).size!==ones.length)continue;
      lookup=Array.from({length:width},(_,i)=>i^1);
      for(const x of ones)lookup[x%width]=x;
      if(!all.every(x=>(lookup[x%width]===x)===run(x)))throw Error('lookup mismatch');
      break;
    }
    return finish('nibble',init,v=>'_mm512_test_epi8_mask(_mm512_shuffle_epi8(lows,_mm512_and_si512('+v+',nib)),_mm512_shuffle_epi8(highs,_mm512_and_si512(_mm512_srli_epi16('+v+',4),nib)))',
      scalar,x=>hi[x>>4]&lo[x&15],{hi,lo,lookup});
  }
  return finish('set','',v=>'('+ones.map(i=>'_mm512_cmpeq_epi8_mask('+v+','+splat(i)+')').join('|')+')',scalar,x=>ones.includes(x));
}
module.exports=classify;
