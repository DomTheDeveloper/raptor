'use strict';
const experimental=require('./experiments.js');
// Match the entire checked loop and its result. Only unbounded local integer
// state is eligible. A failed match must not emit even part of a kernel.
module.exports=function streamfold(fn,env,emit,cli=false){
  const plain=t=>t&&!t.flow&&!t.num&&!t.nonzero&&!t.act&&!t.wraps&&!t.check&&!t.within&&!t.fit;
  if(!plain(fn)||fn.service||fn.externalIO||fn.fields||fn.maybe||fn.type!=='int'||
     fn.params.length!==1||!plain(fn.params[0])||fn.params[0].type!=='text')return false;
  const param=fn.params[0],input=env.get(param.name),body=fn.body;
  const index=body.findIndex(s=>s.k==='for');
  if(input?.type!=='uint8_t'||!input.size||index<1||index>3)return false;
  const loop=body[index],locals=body.slice(0,index);
  if(!plain(loop)||loop.from!==param.name||!locals.every(d=>plain(d)&&
     d.k==='var'&&d.type==='int'&&d.declaration==='int'&&!d.domain&&
     d.floor==null&&d.ceiling==null&&plain(d.e)&&d.e.k==='num'))return false;
  const names=[...locals.map(d=>d.name),loop.name,param.name];
  if(new Set(names).size!==names.length)return false;
  const [a,b,c]=names,x=loop.name;
  // Structural patterns bind names by declaration position. No function or
  // benchmark names enter the decision. An array denotes a binary operator.
  function expr(t,p){
    if(!plain(t))return false;
    if(typeof p==='string')return t.k==='name'&&t.name===p;
    if(!Array.isArray(p))return t.k==='num'&&t.v===BigInt(p);
    return t.k===(p[0]==='and'||p[0]==='or'?'logic':'binary')&&
      t.op===p[0]&&expr(t.a,p[1])&&expr(t.b,p[2]);
  }
  const block=(stmts,pats)=>stmts.length===pats.length&&stmts.every((t,i)=>pats[i](t));
  const set=(name,e)=>t=>plain(t)&&t.k==='set'&&t.name===name&&expr(t.e,e);
  const ret=e=>t=>plain(t)&&t.k==='return'&&expr(t.e,e);
  const branch=(e,yes,no=[])=>t=>plain(t)&&t.k==='if'&&expr(t.e,e)&&block(t.yes,yes)&&block(t.no,no);
  const match=(init,step,end)=>init.length===index&&init.every((v,i)=>expr(locals[i].e,v))&&
    block(loop.body,step)&&block(body.slice(index+1),end);
  const inc=name=>set(name,['+',name,1]);
  const literal=t=>plain(t)&&t.k==='num'&&t.v>=0n&&t.v<=255n?Number(t.v):-1;
  const first=literal(loop.body[0]?.e?.b),second=literal(loop.body[1]?.e?.b);
  let code;
  if(index===1){
    // A convex combination of the prior byte-range state and the new byte
    // stays in 0..255. The largest intermediate is 256*255.
    const weight=literal(loop.body[0]?.e?.a?.a?.a);
    if(weight<1||!match([0],[set(a,['/',['+',['*',weight,a],x],weight+1])],[ret(a)]))
      return false;
    code=smoothed(weight);
  }else if(match([0,0],[
    branch(['>',x,a],[set(a,x)]),
    branch(['>',['-',a,x],b],[set(b,['-',a,x])])
  ],[ret(b)])){
    code=drawdown;
  }else if(match([255,0],[
    branch(['>',x,b],[set(b,x)]),branch(['<',x,a],[set(a,x)])
  ],[branch(['>=',b,a],[ret(['-',b,a])]),ret(0)])){
    code=extrema;
  }else if(first>=0&&second>=0&&first!==second&&match([0,0],[
    branch(['==',x,first],[inc(a)]),
    branch(['==',x,second],[branch(['>',a,0],[set(a,['-',a,1])],[set(b,1)])])
  ],[branch(['and',['==',a,0],['==',b,0]],[ret(1)]),ret(0)])){
    code=balance(first,second);
  }else if(index===3){
    const limit=literal(loop.body[0]?.e?.b?.b);
    const cost=literal(loop.body[0]?.yes?.[0]?.e?.b);
    if(limit<32||cost<1||!match([256,0,0],[
      branch(['or',['!=',a,x],['==',b,limit]],[set(c,['+',c,cost]),set(b,0)]),
      inc(b),set(a,x)
    ],[ret(c)]))return false;
    code=runs(limit,cost);
  }else if(match([0,0],[
    branch(['and',['>=',x,48],['<=',x,57]],
      [set(b,['%',['-',['+',['*',b,10],x],48],10000])],
      [set(a,['+',a,b]),set(b,0)])
  ],[ret(['+',a,b])])){
    code=decimal;
  }else{
    const sep=literal(loop.body[1]?.e?.a?.b);
    if(first<0||sep<0||!match([0,0],[
      branch(['==',x,first],[set(a,['-',1,a])]),
      branch(['and',['==',x,sep],['==',a,0]],[inc(b)])
    ],[ret(b)]))return false;
    code=parity(first,sep);
  }
  // CLI lengths already fit INT32_MAX. Every contribution is <= 9999.
  // External kernels retain the exact fallback for larger inputs.
  if(!cli)emit('if ('+input.size.id+' < 0 || '+input.size.id+' > INT64_MAX / 9999) return false;');
  emit('const uint8_t *const streamData = '+input.id+';');
  emit('const int64_t streamN = '+input.size.id+';');
  emit('int64_t foldResult = 0, cursor = 0;');
  for(const line of code.trim().split('\n'))emit(line);
  return true;
};

const vector=`#if defined(__AVX2__) && !defined(RAPTOR_NO_AVX2) && (defined(__GNUC__) || defined(__clang__))
typedef uint8_t Lanes __attribute__((vector_size(32)));
typedef char Bits __attribute__((vector_size(32)));
auto loadBlock = [&](int64_t pos) {
    Lanes v;
    __builtin_memcpy(&v,streamData+pos,32);
    return v;
};`;
const mask=e=>'uint32_t(__builtin_ia32_pmovmskb256((Bits)('+e+')))';
const extrema=`
unsigned low=255, high=0;
${vector}
if (streamN>=32) {
    Lanes lo=loadBlock(0), hi=lo;
    for (cursor=32; cursor<=streamN-32; cursor+=32) {
        Lanes v=loadBlock(cursor);
        lo=v<lo ? v : lo;
        hi=v>hi ? v : hi;
    }
    // Duplicate lanes do not affect extrema. Overlap the final load
    // instead of doing up to 31 scalar comparisons after a vector loop.
    if (cursor<streamN) {
        Lanes v=loadBlock(streamN-32);
        lo=v<lo ? v : lo;
        hi=v>hi ? v : hi;
        cursor=streamN;
    }
#if defined(__clang__) && __clang_major__ >= 15
    low=__builtin_reduce_min(lo);
    high=__builtin_reduce_max(hi);
#else
    for (unsigned j=0;j<32;++j) {
        if (lo[j]<low) low=lo[j];
        if (hi[j]>high) high=hi[j];
    }
#endif
}
#endif
for (;cursor<streamN;++cursor) {
    unsigned v=streamData[cursor];
    if (v<low) low=v;
    if (v>high) high=v;
}
foldResult=high>=low ? high-low : 0;`;

// The first lane through the first change extends the old run. All runs
// starting within the block fit in one packet because limit >= 32.
function runs(limit,cost){return `
int tail=1;
if (streamN) { foldResult=${cost}; cursor=1; }
${vector}
for (;cursor<=streamN-32;cursor+=32) {
    uint32_t changes=${mask('loadBlock(cursor)!=loadBlock(cursor-1)')};
    tail+=changes ? __builtin_ctz(changes) : 32;
    if (tail>${limit}) { foldResult+=${cost}; tail-=${limit}; }
    if (changes) {
        foldResult+=${cost}*__builtin_popcount(changes);
        tail=1+__builtin_clz(changes);
    }
}
// The last vector has already-consumed lanes on the left. Shift
// them out before counting. A short residue can split a run only once.
if (streamN>32 && cursor<streamN) {
    const int rest=streamN-cursor;
    uint32_t changes=${mask('loadBlock(streamN-32)!=loadBlock(streamN-33)')} >> (32-rest);
    const int prefix=changes ? __builtin_ctz(changes) : rest;
    foldResult+=${cost}*(__builtin_popcount(changes)+(tail+prefix>${limit}));
    cursor=streamN;
}
#endif
for (;cursor<streamN;++cursor) {
    if (tail==${limit} || streamData[cursor]!=streamData[cursor-1]) {
        tail=0;
        foldResult+=${cost};
    }
    ++tail;
}`;}

// Inclusive parity handles a delimiter that is also the toggle byte.
function parity(toggle,sep){return `
uint32_t inside=0;
${vector}
for (;cursor<=streamN-32;cursor+=32) {
    Lanes v=loadBlock(cursor);
    uint32_t q=${mask('v=='+toggle)};
    q^=q<<1; q^=q<<2; q^=q<<4; q^=q<<8; q^=q<<16;
    q^=0u-inside;
    foldResult+=__builtin_popcount(${mask('v=='+sep)} & ~q);
    inside=q>>31;
}
if (streamN>=32 && cursor<streamN) {
    Lanes v=loadBlock(streamN-32);
    const int skip=32-(streamN-cursor);
    uint32_t q=${mask('v=='+toggle)} >> skip;
    q^=q<<1; q^=q<<2; q^=q<<4; q^=q<<8; q^=q<<16;
    q^=0u-inside;
    foldResult+=__builtin_popcount((${mask('v=='+sep)} >> skip) & ~q);
    cursor=streamN;
}
#endif
for (;cursor<streamN;++cursor) {
    unsigned v=streamData[cursor];
    inside^=v==${toggle};
    foldResult+=v==${sep} && !inside;
}`;}

// For at most eight ordered events, bit 1 denotes a close and bit 0
// an open. Padding with opens cannot increase the required entry depth.
const requiredDepth=Array.from({length:256},(_,key)=>{
  let excess=0,need=0;
  for(let k=0;k<8;k++){
    excess+=key>>k&1?1:-1;
    need=Math.max(need,excess);
  }
  return need;
}).join(',');

// A negative prefix is irreversible. Incoming depth covering every close
// proves that a whole block is safe regardless of its internal ordering.
function balance(open,close){return `
int64_t depth=0;
${vector}
auto consumeParens = [&](uint64_t left, uint64_t right) {
    int closes=__builtin_popcountll(right);
    if (depth>=closes) depth+=__builtin_popcountll(left)-closes;
    else if (!left) depth=-1;
#if defined(__BMI2__) && defined(__x86_64__) && !defined(RAPTOR_NO_BMI2)
    else if (__builtin_popcountll(left|right)<=8) {
        static constexpr uint8_t minimumDepth[] = {${requiredDepth}};
        const unsigned key=__builtin_ia32_pext_di(right,left|right);
        if (depth<minimumDepth[key]) depth=-1;
        else depth+=__builtin_popcountll(left)-closes;
    }
#endif
    else {
        uint64_t events=left|right;
        while (events) {
            depth+=(events & (0u-events) & left) ? 1 : -1;
            if (depth<0) break;
            events&=events-1;
        }
    }
};
#if defined(__AVX512BW__) && defined(__clang__) && !defined(RAPTOR_NO_AVX512)
typedef uint8_t Wide __attribute__((vector_size(64)));
typedef char WideMask __attribute__((vector_size(64)));
${experimental.blocks?`// The initial depth is zero. A prefix containing neither event preserves
// both depth and validity. Examine two full blocks at once; the first
// actual event decides whether this zero-depth prefix is already invalid.
// If it opens, replay its block through the ordinary fold, so there is no
// duplicate state update and no special case for later event densities.
for (;cursor<=streamN-128;cursor+=128) {
    Wide v,w;
    __builtin_memcpy(&v,streamData+cursor,64);
    __builtin_memcpy(&w,streamData+cursor+64,64);
    const uint64_t firstOpen=__builtin_ia32_cvtb2mask512((WideMask)(v==${open}));
    const uint64_t firstClose=__builtin_ia32_cvtb2mask512((WideMask)(v==${close}));
    const uint64_t nextOpen=__builtin_ia32_cvtb2mask512((WideMask)(w==${open}));
    const uint64_t nextClose=__builtin_ia32_cvtb2mask512((WideMask)(w==${close}));
    const uint64_t lo=firstOpen|firstClose, hi=nextOpen|nextClose;
    if (lo|hi) {
        // The least set bit selects the earliest event. Test it in the
        // close mask without computing an index or rereading the byte.
        if (lo) {
            if ((lo & (0ULL-lo)) & firstClose) depth=-1;
        } else {
            cursor+=64;
            if ((hi & (0ULL-hi)) & nextClose) depth=-1;
        }
        break;
    }
}
// Form four independent masks before the ordered state updates. Every
// speculative load is inside this complete 256-byte window. A negative
// prefix is terminal, so no later block can repair it.
if (depth>=0) for (;cursor<=streamN-256;cursor+=256) {
${[0,1,2,3].map(i=>`    Wide v${i};
    __builtin_memcpy(&v${i},streamData+cursor+${64*i},64);
    const uint64_t o${i}=__builtin_ia32_cvtb2mask512((WideMask)(v${i}==${open}));
    const uint64_t c${i}=__builtin_ia32_cvtb2mask512((WideMask)(v${i}==${close}));`).join('\n')}
${[0,1,2,3].map(i=>`    consumeParens(o${i},c${i});
    if (depth<0) break;`).join('\n')}
}
if (depth>=0) `:''}for (;cursor<=streamN-64;cursor+=64) {
    Wide v;
    __builtin_memcpy(&v,streamData+cursor,64);
    consumeParens(__builtin_ia32_cvtb2mask512((WideMask)(v==${open})),
                  __builtin_ia32_cvtb2mask512((WideMask)(v==${close})));
    if (depth<0) break;
}
#endif
for (;depth>=0 && cursor<=streamN-32;cursor+=32) {
    Lanes v=loadBlock(cursor);
    consumeParens(${mask('v=='+open)},${mask('v=='+close)});
    if (depth<0) break;
}
if (depth>=0 && streamN>=32 && cursor<streamN) {
    Lanes v=loadBlock(streamN-32);
    unsigned skip=32-(streamN-cursor);
    consumeParens(${mask('v=='+open)} >> skip,${mask('v=='+close)} >> skip);
    cursor=streamN;
}
#endif
for (;depth>=0 && cursor<streamN;++cursor)
    depth+=(streamData[cursor]==${open})-(streamData[cursor]==${close});
foldResult=depth==0;`;}

// Modulo 10000 retains just four digits. Process each run end once. Read
// the actual preceding bytes, even across block boundaries, stopping at zero
// index or a non-digit. Mask out ends already counted in an overlapping load.
const decimal=`
auto digitAt = [&](int64_t i) { return unsigned(streamData[i]-48)<10u; };
int64_t suffixStart = 0;
auto finishRun = [&](int64_t i) {
    int value=streamData[i]-48;
    for (int place=10;place<=1000 && i>suffixStart && digitAt(i-1);place*=10)
        value+=(streamData[--i]-48)*place;
    foldResult+=value;
};
${vector}
// For each digit count its following consecutive digits, capped at four.
// Exactly 0,1,2,3 contribute units, tens, hundreds, thousands. Four or
// more contribute zero. No delimiter or overlapping load is consumed twice.
// Estimate work in the sparse path from a short prefix. Either path is
// exact for every density, even if the rest of the stream differs.
unsigned transitions = 0;
if (streamN>=1024) for (int off=0; off<256; off+=32) {
    Lanes v=loadBlock(off);
    uint32_t hits=${mask("(v>=48) & (v<=57)")};
    transitions+=__builtin_popcount(hits & ~(hits>>1));
}
if (transitions>=6) {
    auto digits = [](Lanes v) { return Lanes((v-uint8_t(48)) < uint8_t(10)); };
    auto sad = [](Lanes v) { return __builtin_ia32_psadbw256((Bits)v,Bits{}); };
    auto ones=sad(Lanes{}), tens=ones, hundreds=ones, thousands=ones;
    for (;cursor<=streamN-36;cursor+=32) {
        Lanes x=loadBlock(cursor);
        Lanes a=digits(x), b=digits(loadBlock(cursor+1)), c=digits(loadBlock(cursor+2));
        Lanes d=digits(loadBlock(cursor+3)), e=digits(loadBlock(cursor+4));
        Lanes v=(x-uint8_t(48)) & a;
        ones+=sad(v & ~b);
        v&=b;
        tens+=sad(v & ~c);
        v&=c;
        hundreds+=sad(v & ~d);
        thousands+=sad(v & d & ~e);
    }
    for (int j=0;j<4;++j)
        foldResult+=ones[j]+10*tens[j]+100*hundreds[j]+1000*thousands[j];
    suffixStart=cursor;
}
// Two overlapping masks agree on all shared positions. Merging them
// first removes both the lookahead and the duplicate end checks.
auto digitBits = [&](int64_t pos) {
    Lanes v=loadBlock(pos);
    return uint64_t(${mask('(v>=48) & (v<=57)')});
};
for (;cursor<streamN-64;cursor+=64) {
    uint64_t bits=digitBits(cursor) | (digitBits(cursor+32)<<32);
    uint64_t ends=bits & ~((bits>>1) | (uint64_t(digitAt(cursor+64))<<63));
    while (ends) { finishRun(cursor+__builtin_ctzll(ends)); ends&=ends-1; }
}
if (streamN-cursor>=32) {
    uint64_t bits=digitBits(cursor) | (digitBits(streamN-32)<<(streamN-cursor-32));
    uint64_t ends=bits & ~(bits>>1);
    while (ends) { finishRun(cursor+__builtin_ctzll(ends)); ends&=ends-1; }
    cursor=streamN;
}
#endif
for (;cursor<streamN;++cursor)
    if (digitAt(cursor) && (cursor+1==streamN || !digitAt(cursor+1))) finishRun(cursor);`;

// A block that does not set a record uses the incoming peak in every lane.
// Otherwise take inclusive prefix maxima within both 16-byte halves, then
// carry the low half's peak across the midpoint. Replayed lanes in the last
// load must contribute zero drop, even when the previous peak came later.
const lanes=f=>Array.from({length:32},(_,i)=>f(i)).join(',');
const scanSteps=[1,2,4,8].map(d=>{
  const shift=lanes(i=>i%16<d ? i-i%16 : i-d);
  return '            p=larger(p,__builtin_shufflevector(p,p,'+shift+'));';
}).join('\n');
const drawdown=`
unsigned peak=0, drop=0;
#if defined(__clang__) || (defined(__GNUC__) && __GNUC__ >= 12)
${vector}
if (streamN>=32) {
    const Lanes offsets={${lanes(i=>i)}};
    auto larger=[](Lanes a,Lanes b) { return a>b ? a : b; };
    Lanes incoming={}, drops={};
    for (;cursor<streamN;cursor+=32) {
        const int64_t pos=cursor<=streamN-32 ? cursor : streamN-32;
        Lanes v=loadBlock(pos);
        if (pos<cursor) v=offsets<uint8_t(cursor-pos) ? incoming : v;
        Lanes peaks=incoming;
        if (${mask('v>incoming')}) {
            Lanes p=v;
${scanSteps}
            p=larger(p,__builtin_shufflevector(p,p,${lanes(i=>Math.min(i,15))}));
            peaks=larger(p,incoming);
            incoming=__builtin_shufflevector(peaks,peaks,${lanes(()=>31)});
        }
        drops=larger(drops,peaks-v);
        if (${mask('drops==255')}) { drop=255; cursor=streamN; break; }
    }
    if (drop<255) for (unsigned j=0;j<32;++j)
        if (drops[j]>drop) drop=drops[j];
}
#endif
#endif
for (;cursor<streamN;++cursor) {
    unsigned v=streamData[cursor];
    if (v>peak) peak=v;
    if (peak-v>drop) drop=peak-v;
    if (drop==255) break;
}
foldResult=drop;`;

// Each step is monotone on [0,255]. If the two endpoints yield the same
// result on a suffix, every possible incoming state yields that result.
// Repeated bytes can keep multiple fixed points forever, so cap speculation
// and replay from the known initial state whenever the endpoints differ.
function smoothed(weight){
  const div=weight+1,shift=Math.log2(div);
  // With arithmetic right shift, s+floor((x-s)/div) needs no multiply.
  const step=Number.isInteger(shift)?
    `#if (-1 >> 1) == -1
    return s+((x-s)>>${shift});
#else
    return (${weight}*s+x)/${div};
#endif`:`    return (${weight}*s+x)/${div};`;
  return `
auto advance=[](int s,int x) {
${step}
};
int state=0;
for (int64_t span=${16*div};span<=${256*div} && span<=streamN/2;span*=4) {
    int low=0, high=255;
    for (int64_t i=streamN-span;i<streamN;++i) {
        low=advance(low,streamData[i]);
        high=advance(high,streamData[i]);
    }
    if (low==high) { state=low; cursor=streamN; break; }
}
for (;cursor<streamN;++cursor)
    state=advance(state,streamData[cursor]);
foldResult=state;`;}
