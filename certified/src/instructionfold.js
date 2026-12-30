'use strict';
const experimental=require('./experiments.js');

// Exact reciprocal reductions for bounded nonnegative scalar inputs.
// Keep all guards from fast.js. Reject locals and expressions that have
// their own arithmetic semantics or checks. See proofs/fusion/Instructions.
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&!x.act;
const exact=x=>plain(x)&&x.type==='int'&&x.declaration==='int'&&!x.domain&&
  !x.nonzero&&x.floor==null&&x.ceiling==null&&x.low==null&&x.high==null;
const u32=0xffffffffn;
function match(e,p){
  if(!plain(e))return false;
  if(typeof p==='string')return e.k==='name'&&e.name===p;
  if(typeof p==='bigint')return e.k==='num'&&e.v===p;
  return Array.isArray(p)&&e.k===(p[0]==='and'?'logic':'binary')&&
    e.op===p[0]&&match(e.a,p[1])&&match(e.b,p[2]);
}
const ret=(s,p)=>plain(s)&&s.k==='return'&&match(s.e,p);
const when=(s,p,r)=>plain(s)&&s.k==='if'&&match(s.e,p)&&s.yes.length===1&&
  s.no.length===0&&ret(s.yes[0],r);

module.exports=function instructionfold(fn,env,line,lit,columns=false){
  const [a,b,c,d,e]=fn.body;
  if(!exact(fn)||fn.service||fn.fields||fn.maybe||fn.externalIO||fn.deep||
      fn.params.some(p=>p.type!=='int'||!plain(p))||!exact(a)||a.k!=='var'||
      !exact(b)||b.k!=='var'||a.name===b.name||env.has(a.name)||env.has(b.name))return false;
  const input=n=>{
    const v=env.get(n);
    return v&&v.lo>=0n&&v.lo<=v.hi&&v.hi<=u32?v:null;
  };
  const src=a.e.a?.name,m=a.e.b?.v,v=input(src);
  if(!v||typeof m!=='bigint'||m<2n||m>u32+1n)return false;
  const x=a.name,y=b.name;
  // Two nonnegative residues at a native radix. The low word is the
  // residue and the carry says exactly whether the sum exceeds m-1.
  // Keep all entry guards and reject constrained locals and returns.
  if((experimental.carry || m===65536n) && fn.body.length===4 && (m===256n||m===65536n||m===4294967296n)){
    const other=b.e.a?.name, rhs=input(other), sum=['+',x,y];
    if(rhs && match(a.e,['%',src,m]) && match(b.e,['%',other,m]) &&
        when(c,['>',sum,m-1n],m-1n) && ret(d,sum)){
      const word='uint'+(m-1n).toString(2).length+'_t';
      // GCC may branch on the carry of a narrow add. Compute both
      // residues in a wider word so the sum is representable and a
      // single unsigned minimum implements the selection.
      const wide=m<=65536n?'uint32_t':'uint64_t';
      // In a scalar word add the carry directly selects the limit. Start
      // with a zero-extended left word so the unmodified high bits are
      // zero on the no-carry path. The second input needs no extension.
      if(!columns&&m===65536n){
        line('#if defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__) && defined(__tune_znver4__)');
        line('uint64_t satWord = uint16_t('+v.id+');');
        line('__asm__("add{w %w1, %w0| %w0, %w1}; cmovc{q %2, %0| %0, %2}" : "+&r"(satWord) : "r"('+rhs.id+'), "r"(uint64_t(65535)) : "cc");');
        line('const int64_t foldResult = satWord;');
        line('#elif defined(__GNUC__) && !defined(__clang__)');
      }else line('#if defined(__GNUC__) && !defined(__clang__)');
      line('const '+wide+' satSum = '+wide+'('+word+'('+v.id+')) + '+wide+'('+word+'('+rhs.id+'));');
      line('const int64_t foldResult = std::min<'+wide+'>(satSum, '+(m-1n)+'u);');
      line('#else');
      line(word+' satSum;');
      line('const bool satCarry = __builtin_add_overflow('+word+'('+v.id+'), '+
        word+'('+rhs.id+'), &satSum);');
      // Keep the carry visible to the backend so it can select a native
      // saturating add or a full-register conditional move.
      line('const '+word+' satLimit = '+(m-1n)+'u;');
      line('const int64_t foldResult = satCarry ? satLimit : satSum;');
      line('#endif');
      return true;
    }
  }
  if(m>u32)return false;
  if(fn.body.length===5&&match(a.e,['/',src,m])){
    const h=m/2n,up=['+',x,1n];
    if(m%2n||!match(b.e,['%',src,m])||!when(c,['>',y,h],up)||
        !when(d,['and',['==',y,h],['==',['%',x,2n],1n]],up)||!ret(e,x))return false;
    // S = 2^k, C = ceil(S/m). With P = value*C, require
    // 0 <= P*m - value*S < D*m <= S. P/S then has the same integer
    // quotient as value/m. Bias by half a unit on odd quotients and
    // D less on even ones. The limit keeps all products below 2^63.
    for(let k=1n;k<=31n;k++){
      const S=1n<<k,C=(S+m-1n)/m;
      if(S<m||C*m===S)continue;
      const D=1n<<BigInt((S/m).toString(2).length-1);
      if(v.hi*(C*m-S)>=D*m)continue;
      line('const uint64_t scaledQuotient = uint64_t('+v.id+') * '+C+'u;');
      line('const int64_t foldResult = (scaledQuotient + '+(S/2n-D)+
        'u + (scaledQuotient / '+S+'u % 2u) * '+D+'u) / '+S+'u;');
      return true;
    }
    return false;
  }
  if(fn.body.length!==4||!match(a.e,['%',src,m])||!exact(c)||c.k!=='var'||
      c.name===x||c.name===y||env.has(c.name))return false;
  const right=b.e.a?.name,weight=c.e.a?.a?.name,scale=c.e.a?.b?.v;
  const t=input(right),f=input(weight),w=c.name,M=m-1n;
  if(!t||!f||typeof scale!=='bigint'||scale<1n||scale>u32||
      !match(b.e,['%',right,m])||!match(c.e,['%',['/',weight,scale],m])||
      !ret(d,['/',['+',['+',['*',x,w],['*',y,['-',M,w]]],M/2n],M]))return false;
  // Complementary weights sum to M, so the numerator N never exceeds M².
  // For a binary radix m, S=m³ and C=(S-1)/M. Replacing division by M
  // with C/S and adding y to the numerator changes the value scaled
  // by S*M by y*M-N, at most M² in magnitude. Since M is odd the
  // nearest rounding threshold is at least S/2 away, greater than M².
  // N*C+y = (x-y)*w*C + y*S. Keep the difference signed, and narrow
  // only after the nonnegative sum is complete.
  const S=m*m*m,C=m*m+m+1n;
  if((m&(m-1n))||M<3n||M*M*C+M+S/2n>u32)return false;
  line('const uint32_t mixLeft = uint32_t('+v.id+') % '+m+'u, mixRight = uint32_t('+t.id+') % '+m+'u;');
  line('const uint32_t mixWeight = uint32_t('+f.id+') / '+scale+'u % '+m+'u;');
  // Alternative anchored at the left endpoint. Unsigned arithmetic
  // is exact modulo 2^32, and the complete scaled result fits there.
  line('#if defined(__clang__) && defined(__x86_64__) && defined(__tune_corei7__) && defined(__AVX512VNNI__)');
  line('const uint32_t anchoredScale = mixWeight * '+C+'u - '+S+'u;');
  line('const int64_t foldResult = ((mixLeft - mixRight) * anchoredScale + mixLeft * '+S+'u + '+(S/2n)+'u) / '+S+'u;');
  line('#else');
  line('const int32_t mixDelta = (int32_t(mixLeft) - int32_t(mixRight)) * int32_t(mixWeight);');
  line('const int64_t foldResult = uint32_t(int64_t(mixDelta) * '+C+' + mixRight * '+S+
    'u + '+(S/2n)+'u) / '+S+'u;');
  line('#endif');
  return true;
};

// Recognize complete array kernels only after fast.columns has admitted the
// scalar function. The block path reads original inputs, so match that AST.
module.exports.blocks=function blocks(fn,intervals){
  const [a,b,c,d]=fn.body;
  if(!exact(fn)||fn.params.some(p=>!plain(p)))return null;
  const names=fn.params.map(p=>p.name);
  if(fn.body.length===1){
    const k=a.e?.b?.v;
    if(typeof k!=='bigint'||k<2n||k>u32||(k&(k-1n)))return null;
    for(const [i,name] of names.entries()){
      if(BigInt(intervals[i][1])+k-1n<=u32&&ret(a,['*',['/',['+',name,k-1n],k],k]))
        return {kind:'round',arg:'ab'[i],mask:k-1n};
    }
  }
  // T(x+y) + y. The sum and its successor fit in 32 bits and their
  // product fits in a signed word. Check the smaller IFMA limits separately.
  if(fn.body.length===2&&exact(a)&&a.k==='var'&&!names.includes(a.name)){
    const s=a.name,sum=BigInt(intervals[0][1])+BigInt(intervals[1][1]);
    const product=sum*(sum+1n);
    if(sum<u32&&product<1n<<63n&&
       (match(a.e,['+',...names])||match(a.e,['+',...names.slice().reverse()]))){
      for(const [i,name] of names.entries()){
        if(ret(b,['+',['/',['*',s,['+',s,1n]],2n],name]))
          return {kind:'triangle',arg:'ab'[1-i],offset:'ab'[i],
            ifma:product<1n<<52n&&2n*BigInt(intervals[i][1])<=u32};
      }
    }
  }
  if(fn.body.length!==4||!exact(a)||a.k!=='var'||!exact(b)||b.k!=='var'||
     a.name===b.name||names.includes(a.name)||names.includes(b.name))return null;
  const sum=['+',a.name,b.name],m=a.e.b?.v;
  if((m!==65536n&&m!==256n)||!when(c,['>',sum,m-1n],m-1n)||!ret(d,sum))return null;
  for(const [x,y] of [names,names.slice().reverse()]){
    if(match(a.e,['%',x,m])&&match(b.e,['%',y,m]))
      return {kind:'saturate',bits:m===256n?8:16,mask:m-1n};
  }
  return null;
};
