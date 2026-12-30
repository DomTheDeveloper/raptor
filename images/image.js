// Raptor compiler for explicit image reductions.
// Both C backends consume the same checked shape. No source expression or
// user-selected local name is ever copied into the generated C.
'use strict';

class Refusal extends Error {
 constructor(code,line,message){super(message);this.code=code;this.line=line}
}
function refuse(code,line,message){throw new Refusal(code,line,message)}
const keywords=new Set(['def','finite','open','forever','for','while','in','range',
 'var','let','return','u8','u16','u32','i8','i16','i32','int','if','elif','else',
 'print','match','pass','unsafe','error','Result','true','false']);
const MAX32=4294967295;

// Tokenize each nonempty source line, preserving the indentation and line
// number. Sticky matching prevents skipping a malformed token.
function tokenize(source){
 if(typeof source!=='string'||source.length>16384)
  refuse('Source',0,'Expected up to 16 KiB of ASCII source.');
 const rows=[],lines=source.replace(/\r\n/g,'\n').split('\n');
 if(lines.length>256)refuse('Budget',0,'At most 256 lines per image function.');
 const token=/ +|->|\+=|[a-zA-Z_][a-zA-Z_0-9]*|[0-9]+|[\[\]()=,:+\/]/y;
 for(let i=0;i<lines.length;i++){
  const line=i+1,raw=lines[i];
  if(/[^\x20-\x7e]/.test(raw))refuse('Token',line,'Expected spaces and printable ASCII.');
  const body=raw.split('#',1)[0].trimEnd();
  if(!body)continue;
  const indent=body.length-body.trimStart().length,words=[];
  let pos=indent;
  while(pos<body.length){
   token.lastIndex=pos;
   const match=token.exec(body);
   if(!match)refuse('Token',line,'Unexpected character at column '+(pos+1)+'.');
   if(match[0][0]!==' ')words.push(match[0]);
   pos=token.lastIndex;
  }
  rows.push({line,indent,words});
 }
 return rows;
}

// Parse a complete function and bind its roles by identity. The matrix
// appearing on the sole assignment is the implicit output. The return
// must name that same matrix. Distinct roles cannot shadow one another.
function parse(source){
 const rows=tokenize(source);
 let row=0,at=0,tokens=[],line=0;
 const names=new Set();
 function syntax(message){refuse('Syntax',line,message)}
 function end(){if(at!==tokens.length)syntax('Unexpected tokens at end of statement.')}
 function begin(depth){
  end();
  if(row>=rows.length)refuse('Syntax',line+1,'Expected another statement.');
  const r=rows[row++];line=r.line;tokens=r.words;at=0;
  if(r.indent!==depth*4)refuse('Indent',line,'Expected '+depth*4+' spaces before this statement.');
  return line;
 }
 function take(word){if(tokens[at]!==word)return false;at++;return true}
 function expect(...words){for(const w of words)if(!take(w))syntax('Expected '+w+'.')}
 function bind(){
  const id=tokens[at++];
  if(!id||!/^[a-zA-Z_][a-zA-Z_0-9]{0,63}$/.test(id)||keywords.has(id))
   refuse('Identifier',line,'Expected a fresh identifier of up to 64 characters.');
  if(names.has(id))refuse('Rebind',line,'The name '+id+' already has a role.');
  names.add(id);return id;
 }
 function use(id){if(!take(id))refuse('Binding',line,'Expected a reference to '+id+'.')}
 function number(){
  const text=tokens[at++];
  if(!text||!/^(0|[1-9][0-9]{0,9})$/.test(text)||Number(text)>MAX32)
   refuse('Literal',line,'Expected a decimal u32 literal without leading zeroes.');
  return Number(text);
 }
 function positive(){
  const n=number();
  if(!n)refuse('Shape',line,'Every dimension and iteration count must be positive.');
  return n;
 }
 function shape(){
  expect('u8','[');const h=positive();expect(',');const w=positive();expect(']');
  return [h,w];
 }
 function loop(depth){
  begin(depth);expect('for');const id=bind();expect('in','range','(');
  let count=number();
  if(take(',')){
   if(count!==0)refuse('Range',line,'Image loops start at zero.');
   count=number();
  }
  if(count===0)refuse('Range',line,'Every image loop must execute at least once.');
  expect(')',':');return {id,count,line};
 }

 const header=begin(0);
 take('finite');expect('def');const name=bind();expect('(');const src=bind();expect(':');
 const input=shape();expect(')','->');const output=shape();expect(':');
 const y=loop(1),x=loop(2);
 begin(3);expect('var');const sum=bind();expect(':','u32','=','0');
 const dy=loop(3),dx=loop(4);
 begin(5);use(sum);
 if(!take('+=')){expect('=');use(sum);expect('+')}
 const widen=take('u32');if(widen)expect('(');
 use(src);expect('[');use(y.id);expect('+');use(dy.id);expect(',');
 use(x.id);expect('+');use(dx.id);expect(']');if(widen)expect(')');
 const store=begin(3),dst=bind();expect('[');use(y.id);expect(',');use(x.id);
 expect(']','=','(');use(sum);expect('+');const offset=number();expect(')','/');
 const divisor=number();
 begin(1);expect('return');use(dst);end();
 if(row<rows.length)refuse('Syntax',rows[row].line,'Unexpected statement after return.');
 return {name,input,output,y,x,dy,dx,offset,divisor,header,store};
}

function analyze(tree,options){
 const {input,output,name,y,x,dy,dx,header,store,offset,divisor}=tree;
 const [h,w]=input,[oh,ow]=output,kh=dy.count,kw=dx.count;
 if(y.count!==oh||x.count!==ow)
  refuse('Coverage',y.count!==oh?y.line:x.line,'The loops must write each output pixel exactly once.');
 if(kh>h||kw>w||oh!==h-kh+1||ow!==w-kw+1)
  refuse('Shape',header,'Expected output size input minus window plus one on each axis.');
 // Bound the flat index and pointer offsets even on 32-bit ABIs.
 if(h*w>2147483647)refuse('Budget',header,'The input must fit in 2^31 - 1 bytes.');
 const area=kh*kw,columnMax=255*kh,sumMax=255*area;
 if(!divisor)refuse('DivideByZero',store,'The divisor must be positive.');
 if(sumMax>MAX32||sumMax+offset>MAX32)
  refuse('Overflow',store,'The sum or rounded numerator could overflow u32.');
 if(divisor!==area||offset!==Math.floor(area/2))
  refuse('Normalization',store,'Expected floor(window area / 2) for the bias and window area for the divisor.');
 const numeratorMax=sumMax+offset,pixelMax=Math.floor(numeratorMax/divisor);
 if(pixelMax>255)refuse('Overflow',store,'The output pixel could exceed u8.');
 const columnBytes=columnMax<=255?1:columnMax<=65535?2:4;
 if(columnBytes*w>262144)
  refuse('Budget',header,'The rolling column array would exceed 256 KiB.');
 const direct=options.direct===true;
 const reads=direct?BigInt(oh)*BigInt(ow)*BigInt(area):BigInt(w)*BigInt(kh+2*(oh-1));
 const symbol=options.name===undefined?'raptor_run':options.name;
 if(typeof symbol!=='string'||!/^raptor_[a-zA-Z0-9_]{1,32}$/.test(symbol))
  refuse('ExportName',0,'Use a short export name starting with raptor_.');
 return {
  schema:'raptor.image.v1',name,export:symbol,input,output,window:[kh,kw],offset,divisor,
  bounds:{columnMax,sumMax,numeratorMax,pixelMax},
  strategy:direct?'direct':'rolling',columnBytes,scratchBytes:direct?0:w*columnBytes,
  sourceReads:reads>BigInt(Number.MAX_SAFE_INTEGER)?String(reads):Number(reads),
  obligations:[
   'Output loops cover the declared matrix once in row-major order.',
   'The largest input coordinate is ('+(oh+kh-2)+', '+(ow+kw-2)+').',
   'Every byte is in 0..255 and the rounded numerator fits u32.',
   'The positive divisor equals the area and the quotient fits u8.',
   ...(direct?[]:['Every departing row or column is present before subtraction.',
                  'Every entering row or column restores a full window.'])
  ]
 };
}

// Unsigned integer reciprocal synthesis. An upward reciprocal M/S is exact
// for 0 <= n <= U when U*(M*d-S)<S. The kernel can also use a downward
// reciprocal if U<S with one remainder test to correct its possible deficit.
function reciprocal(d,U,integer){
 for(let k=0;k<=24;k++){
  const S=2**k,M=Math.ceil(S/d);
  if(M*U<=MAX32 && BigInt(U)*BigInt(M*d-S)<BigInt(S))
   return {kind:'ceiling',multiplier:M,shift:k,scale:S};
 }
 if(U<2**24){
  // Use an exactly representable upper reciprocal. An explicit round-up
  // below 256 adds less than one binary32 ULP (at most 2^-16).
  for(let k=25;!integer && k<=39;k++){
   const S=2**k,M=Math.ceil(S/d);
   if(M<=2**24 && BigInt(U)*BigInt(M*d-S)*65536n+BigInt(S)*BigInt(d)<BigInt(S)*65536n)
    return {kind:'ceiling-f32',multiplier:M,shift:k,scale:S,ulpDenominator:65536};
  }
  const S=2**24,M=Math.floor(S/d);
  if(M*U<=MAX32)return {kind:'floor-and-correct',multiplier:M,shift:24,scale:S};
 }
 return null;
}
function choose(c,{scalar,integer}){
 const [,ow]=c.output;
 if(c.strategy==='direct')return {kind:'direct'};
 if(scalar || ow<=16 || c.columnBytes!==2)return {kind:'scalar'};
 const div=reciprocal(c.divisor,c.bounds.numeratorMax,integer);
 if(!div)return {kind:'scalar'};
 let lanes=16;
 if(ow>=33 && c.bounds.numeratorMax<=65535 && div.kind==='ceiling'
    && div.multiplier<=65535 && div.shift<=31){
  const s=Math.max(0,16-div.shift);
  if(div.multiplier*2**s<65536)lanes=32;
 }
 return {kind:lanes===32 && c.window[1]<=8?'tree':'prefix',target:'AVX512F+BW',fallback:'scalar',lanes,div};
}
function vectorLoop(c){
 const {lanes,div}=c.schedule,[oh,ow]=c.output,[kh,kw]=c.window;
 const bits=512/lanes,suffix='epi'+bits;
 const lines=[
  '#if defined(__AVX512F__) && defined(__AVX512BW__)',
  '        __m512i carry = _mm512_set1_'+suffix+'(sum);',
  '        for (; x + '+lanes+'u <= '+ow+'u; x += '+lanes+'u) {'
 ];
 if(lanes===16){
  if(c.bounds.columnMax<=32767){
   lines.push(
    '            __m256i lo = _mm256_loadu_si256((const __m256i *)(col + x - 1));',
    '            __m256i hi = _mm256_loadu_si256((const __m256i *)(col + x + '+(kw-1)+'u));',
    '            __m512i d = _mm512_cvtepi16_epi32(_mm256_sub_epi16(hi, lo));');
  }else{
    lines.push(
   '            __m512i lo = _mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(col + x - 1)));',
   '            __m512i hi = _mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(col + x + '+(kw-1)+'u)));',
   '            __m512i d = _mm512_sub_epi32(hi, lo);');
  }
  for(const step of [1,2,4,8])lines.push('            d = _mm512_add_epi32(d, _mm512_alignr_epi32(d, _mm512_setzero_si512(), '+(16-step)+'));');
  lines.push(
   '            __m512i sums = _mm512_add_epi32(carry, d);',
   '            carry = _mm512_add_epi32(carry, _mm512_permutexvar_epi32(_mm512_set1_epi32(15), d));',
   '            __m512i num = _mm512_add_epi32(sums, _mm512_set1_epi32('+c.offset+'));');
  if(div.kind==='ceiling-f32'){
   lines.push(
    '            __m512 vf = _mm512_cvtepi32_ps(num);',
    '            __m512 scale = _mm512_set1_ps(0x'+div.multiplier.toString(16)+'p-'+div.shift+'f);',
    '            __m512 prod = _mm512_mul_round_ps(vf, scale, _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);',
    '            __m512i q = _mm512_cvtt_roundps_epi32(prod, _MM_FROUND_NO_EXC);');
  }else lines.push(
   '            __m512i q = _mm512_srli_epi32(_mm512_mullo_epi32(num, _mm512_set1_epi32('+div.multiplier+')), '+div.shift+');');
  if(div.kind==='floor-and-correct')lines.push(
   '            __m512i divisor = _mm512_set1_epi32('+c.divisor+');',
   '            __m512i rem = _mm512_sub_epi32(num, _mm512_mullo_epi32(q, divisor));',
   '            q = _mm512_mask_add_epi32(q, _mm512_cmpge_epu32_mask(rem, divisor), q, _mm512_set1_epi32(1));');
  lines.push('            _mm_storeu_si128((__m128i *)(row + x), _mm512_cvtepi32_epi8(q));');
 }else{
  lines.push('            __m512i lo = _mm512_loadu_si512(col + x - 1);',
   '            __m512i hi = _mm512_loadu_si512(col + x + '+(kw-1)+'u);',
   '            __m512i d = _mm512_sub_epi16(hi, lo);');
  for(const step of [2,4,8])lines.push('            d = _mm512_add_epi16(d, _mm512_bslli_epi128(d, '+step+'));');
  for(const step of [1,2]){
   const idx=Array.from({length:32},(_,i)=>Math.max(0,(Math.floor(i/8)-step+1)*8-1)).reverse();
   lines.push('            d = _mm512_add_epi16(d, _mm512_maskz_permutexvar_epi16('+(step===1?'0xffffff00u':'0xffff0000u')+',',
    '                _mm512_set_epi16('+idx.join(',')+'), d));');
  }
  const m=div.multiplier*2**Math.max(0,16-div.shift);
  lines.push(
   '            __m512i sums = _mm512_add_epi16(carry, d);',
   '            carry = _mm512_add_epi16(carry, _mm512_permutexvar_epi16(_mm512_set1_epi16(31), d));',
   '            __m512i num = _mm512_add_epi16(sums, _mm512_set1_epi16('+c.offset+'));',
   '            __m512i q = _mm512_mulhi_epu16(num, _mm512_set1_epi16('+(m>32767?m-65536:m)+'));',
   '            q = _mm512_srli_epi16(q, '+Math.max(0,div.shift-16)+');',
   '            _mm256_storeu_si256((__m256i *)(row + x), _mm512_cvtepi16_epi8(q));');
 }
 lines.push('        }','        sum = (uint32_t)_mm_cvtsi128_si32(_mm512_castsi512_si128(carry))'+(lanes===32?' & 65535u':'')+';','#endif');
 return lines;
}

// For a short horizontal window independent trees may cost fewer instructions
// than scan shuffles. Recomputing the last complete vector handles all tails.
function treeLoop(c){
 const {div}=c.schedule,[,ow]=c.output,[,kw]=c.window;
 const lines=['#if defined(__AVX512F__) && defined(__AVX512BW__)',
  '        for (size_t x = 0;; x += 32u) {',
  '            if (x > '+(ow-32)+'u) x = '+(ow-32)+'u;'];
 let id=0;
 function add(l,r){
  const expr=r-l===1?'_mm512_loadu_si512(col + x + '+l+'u)':
      '_mm512_add_epi16('+add(l,(l+r)>>1)+', '+add((l+r)>>1,r)+')';
  const name='v'+id++;
  lines.push('            __m512i '+name+' = '+expr+';');
  return name;
 }
 const sum=add(0,kw);
 const m=div.multiplier*2**Math.max(0,16-div.shift);
 lines.push('            __m512i num = _mm512_add_epi16('+sum+', _mm512_set1_epi16('+c.offset+'));',
  '            __m512i q = _mm512_mulhi_epu16(num, _mm512_set1_epi16('+(m>32767?m-65536:m)+'));',
  '            q = _mm512_srli_epi16(q, '+Math.max(0,div.shift-16)+');',
  '            _mm256_storeu_si256((__m256i *)(row + x), _mm512_cvtepi16_epi8(q));',
  '            if (x == '+(ow-32)+'u) break;',
  '        }','#else');
 return lines;
}

function lower(c){
 const [h,w]=c.input,[oh,ow]=c.output,[kh,kw]=c.window;
 const lines=['/* Raptor '+c.strategy+' rectangular average. */',
  '#include <stddef.h>','#include <stdint.h>',
  ...(c.schedule.target?['#if defined(__AVX512F__) && defined(__AVX512BW__)','#include <immintrin.h>','#endif']:[]),
  'int '+c.export+'(const uint8_t *src, size_t n, uint8_t *dst, size_t m) {',
  '    if (!src || !dst || n != '+h*w+'u || m != '+oh*ow+'u) return 0;',
  // A flat byte-addressed host is part of this foreign ABI. Compare
  // addresses as unsigned integers without subtracting unrelated pointers.
  '    const uintptr_t a = (uintptr_t)src, b = (uintptr_t)dst;',
  '    if (b >= a ? b - a < n : a - b < m) return 0;'];
 const normalize='(uint8_t)((sum + '+c.offset+'u) / '+c.divisor+'u)';
 if(c.strategy==='direct'){
  lines.push(
   '    for (size_t y = 0; y < '+oh+'u; ++y) {',
   '        for (size_t x = 0; x < '+ow+'u; ++x) {',
   '            uint32_t sum = 0;',
   '            for (size_t dy = 0; dy < '+kh+'u; ++dy)',
   '                for (size_t dx = 0; dx < '+kw+'u; ++dx)',
   '                    sum += src[(y + dy) * '+w+'u + x + dx];',
   '            dst[y * '+ow+'u + x] = '+normalize+';',
   '        }',
   '    }');
 }else{
  const type='uint'+8*c.columnBytes+'_t';
  lines.push(
   '    '+type+' col['+w+'];',
   '    for (size_t j = 0; j < '+w+'u; ++j) col[j] = src[j];');
  if(kh>1)lines.push(
   '    for (size_t r = 1; r < '+kh+'u; ++r)',
   '        for (size_t j = 0; j < '+w+'u; ++j)',
   '            col[j] = ('+type+')(col[j] + src[r * '+w+'u + j]);');
  lines.push('    for (size_t y = 0; y < '+oh+'u; ++y) {');
  if(oh>1)lines.push(
   '        if (y) {',
   '            const uint8_t *leaving = src + (y - 1) * '+w+'u;',
   '            const uint8_t *entering = leaving + '+kh*w+'u;',
   '            for (size_t j = 0; j < '+w+'u; ++j)',
   '                col[j] = ('+type+')(col[j] - leaving[j] + entering[j]);',
   '        }');
  lines.push(
   '        uint8_t *row = dst + y * '+ow+'u;',
   ...(c.schedule.kind==='tree'?treeLoop(c):[]),
   '        uint32_t sum = 0;',
   '        for (size_t j = 0; j < '+kw+'u; ++j) sum += col[j];',
   '        row[0] = '+normalize+';');
  if(ow>1)lines.push(
   '        size_t x = 1;',
   ...(c.schedule.kind==='prefix'?vectorLoop(c):[]),
   '        for (; x < '+ow+'u; ++x) {',
   '            sum -= col[x - 1];',
   '            sum += col[x + '+(kw-1)+'u];',
   '            row[x] = '+normalize+';',
   '        }');
  if(c.schedule.kind==='tree')lines.push('#endif');
  lines.push('    }');
 }
 lines.push('    return 1;','}','');
 return lines.join('\n');
}

function compile(source,options={}){
 try{
  if(!options||typeof options!=='object'||Array.isArray(options)||
      Object.keys(options).some(key=>key!=='name'&&key!=='direct'&&key!=='scalar'&&key!=='integer')||
      (options.integer!==undefined&&typeof options.integer!=='boolean')||(options.integer&&(options.direct||options.scalar))||
      (options.scalar!==undefined&&typeof options.scalar!=='boolean')||(options.scalar&&options.direct)||
      (options.direct!==undefined&&typeof options.direct!=='boolean'))
   refuse('Options',0,'Use name and at most one of direct, scalar or integer.');
  const certificate=analyze(parse(source),options);
  certificate.schedule=choose(certificate,options);
  return {ok:true,certificate,code:lower(certificate)};
 }catch(error){
  if(!(error instanceof Refusal))throw error;
  return {ok:false,code:error.code,line:error.line,message:error.message};
 }
}
module.exports=Object.freeze({compile});
