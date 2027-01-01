'use strict';
// Reduce a pair of contiguous u8 slices. Their offsets may be invariant
// scalars or row * stride. Recognize only ordinary, exact count-up loops.
// An unsuccessful word path restarts in the exact backend.
const max=(1n<<63n)-1n;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&
  !x.act&&!x.nonzero&&!x.auto&&!x.path;
const ref=(x,k)=>plain(x)&&x.k==='name'&&x.name===k;
const binary=(x,op)=>plain(x)&&x.k==='binary'&&x.op===op;
const unrestricted=x=>plain(x)&&x.k==='var'&&x.type==='int'&&
  x.declaration==='int'&&!x.domain&&x.floor==null&&x.ceiling==null&&
  x.high==null&&x.low==null;

module.exports=function denseDot(s,env,fresh,line,fn){
  if(!fn.service&&!fn.gives&&s.counter&&s.body.length===3&&
     require('./dense-fill')(s,env,fresh,line))return true;
  if(fn.service||fn.gives||!plain(s)||s.k!=='while'||s.body.length!==2||
     !s.counter||!binary(s.e,'<'))return false;
  const k=s.counter.name,[sum,step]=s.body;
  if(!ref(s.e.a,k)||!plain(step)||step.k!=='set'||step.name!==k||
     !binary(step.e,'+')||!ref(step.e.a,k)||!plain(step.e.b)||
     step.e.b.k!=='num'||step.e.b.v!==1n)return false;
  if(!plain(sum)||sum.k!=='set'||sum.name===k||!binary(sum.e,'+')||
     !ref(sum.e.a,sum.name)||!binary(sum.e.b,'*'))return false;
  const index=env.get(k),target=env.get(sum.name);
  if(!unrestricted(index?.decl)||!unrestricted(target?.decl))return false;
  function scalar(x){
    if(!plain(x))return null;
    if(x.k==='num'&&x.v>=0n&&x.v<=max)return x.v+'LL';
    if(x.k!=='name'||x.name===k||x.name===sum.name)return null;
    const v=env.get(x.name);
    return v&&!v.size&&v.hi<=max?v.id:null;
  }
  function slice(e){
    if(!plain(e)||e.k!=='index'||e.more)return null;
    const a=env.get(e.name);
    if(!a?.size||a.type!=='uint8_t'||a.owner||a.room||a.packed)return null;
    if(ref(e.index,k))return {a,base:'0'};
    if(!binary(e.index,'+')||!ref(e.index.b,k))return null;
    const x=e.index.a;
    if(binary(x,'*')){
      const i=scalar(x.a),stride=scalar(x.b);
      // Both factors are signed machine words. The exact product, plus
      // the initial index and trip count, fits in signed 128 bits.
      return i&&stride?{a,base:'__int128('+i+') * '+stride}:null;
    }
    const base=scalar(x);
    return base?{a,base:'__int128('+base+')'}:null;
  }
  const limit=scalar(s.e.b),left=slice(sum.e.b.a),right=slice(sum.e.b.b);
  if(!limit||!left||!right)return false;
  const count=fresh(),n=fresh(),total=fresh(),i=fresh(),next=fresh();
  line('if ('+index.id+' < '+limit+') { // checked dense byte dot');
  line('    const __int128 '+count+' = __int128('+limit+') - '+index.id+';');
  // Every intermediate sum of products fits in a signed 32-bit word
  // when there are at most floor(INT32_MAX / (255*255)) terms.
  line('    if ('+count+' > 33025) return false;');
  line('    const uint32_t '+n+' = uint32_t('+count+');');
  const [a,b]=[left,right].map(({a,base})=>{
    const pos=fresh(),ptr=fresh();
    line('    const __int128 '+pos+' = '+base+' + '+index.id+';');
    line('    if ('+pos+' < 0 || '+pos+' + '+count+' > '+a.size.id+') return false;');
    line('    const uint8_t *const '+ptr+' = '+a.id+' + int64_t('+pos+');');
    return ptr;
  });
  line('    int32_t '+total+' = 0;');
  line('    uint32_t '+i+' = 0;');
  // VNNI multiplies unsigned by signed bytes. In each byte b, the low
  // part is 0..127, the high part is 0 or -128. Their difference is b.
  // Independent positive and negative sums fit by the same bound.
  line('#if defined(__GNUC__) && !defined(__clang__) && __GNUC__ >= 12 && defined(__AVX512VNNI__) && defined(__AVX512BW__)');
  line('    using Words = int __attribute__((vector_size(64)));');
  line('    Words pos{}, neg{};');
  const partial=()=>{
    line('        pos = __builtin_ia32_vpdpbusd_v16si(pos, x, y & 0x7f7f7f7f);');
    line('        neg = __builtin_ia32_vpdpbusd_v16si(neg, x, y & ~0x7f7f7f7f);');
  };
  line('#pragma GCC unroll 4');
  line('    for (; '+i+' + 64 <= '+n+'; '+i+' += 64) {');
  line('        Words x, y;');
  line('        __builtin_memcpy(&x, '+a+' + '+i+', 64);');
  line('        __builtin_memcpy(&y, '+b+' + '+i+', 64);');
  partial();
  line('    }');
  // The tail contains 1..63 live bytes. Mask both loads so no byte
  // beyond either checked slice is read, even at a page boundary.
  line('    if ('+i+' < '+n+') {');
  line('        using Bytes = char __attribute__((vector_size(64)));');
  line('        const uint64_t live = (uint64_t(1) << ('+n+' - '+i+')) - 1;');
  line('        Words x = (Words)__builtin_ia32_loaddquqi512_mask((const char*)('+a+' + '+i+'), Bytes{}, live);');
  line('        Words y = (Words)__builtin_ia32_loaddquqi512_mask((const char*)('+b+' + '+i+'), Bytes{}, live);');
  partial();
  line('    }');
  line('    const Words sums = pos - neg;');
  line('    for (int lane=0; lane<16; ++lane) '+total+' += sums[lane];');
  line('#else');
  line('    for (; '+i+' < '+n+'; ++'+i+') '+total+' += int('+a+'['+i+']) * '+b+'['+i+'];');
  line('#endif');
  // All terms are nonnegative. If the final value fits then so does
  // each prefix, even when the starting value was negative.
  line('    int64_t '+next+';');
  line('    if (__builtin_add_overflow('+target.id+', int64_t('+total+'), &'+next+')) return false;');
  line('    '+target.id+' = '+next+';');
  line('    '+index.id+' = '+limit+';');
  line('}');
  return true;
};
