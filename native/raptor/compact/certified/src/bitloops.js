'use strict';
// Recognize whole integer loops that consume binary digits per step.
// The caller checks the input domains and requirements. Here we prove the
// ranges of *all* stores we remove, including the final unused loop update.
const MAX=(1n<<63n)-1n, skip=Symbol('not a binary fold');
const need=ok=>{if(!ok)throw skip};
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.check&&!x.act&&
  (!x.fit||Array.isArray(x.fit)&&x.fit.every(c=>!c.check&&['over','under','zero'].includes(c.k)));
function range(d,lo,hi){
  need(lo>=0n&&lo<=hi&&hi<=MAX&&(!d.nonzero||lo>0n)&&
    (!d.domain||lo>=d.domain[0]&&hi<=d.domain[1])&&
    lo>=(d.floor??0n)&&hi<=(d.ceiling??MAX)&&lo>=(d.low??0n)&&hi<=(d.high??MAX));
}
// Patterns contain only bound identifiers, bigint literals and binary nodes.
function matches(e,p){
  if(!plain(e))return false;
  if(typeof p==='bigint')return e.k==='num'&&e.v===p;
  if(typeof p==='string')return e.k==='name'&&e.name===p;
  return Array.isArray(p)&&e.k==='binary'&&e.op===p[0]&&matches(e.a,p[1])&&matches(e.b,p[2]);
}
const set=(s,n,e)=>plain(s)&&s.k==='set'&&s.name===n&&matches(s.e,e);
const branch=(s,test,yes=1,no=0)=>plain(s)&&s.k==='if'&&matches(s.e,test)&&s.yes.length===yes&&s.no.length===no;
const bit=n=>['%',n,2n],half=n=>['/',n,2n];
const width=n=>n===0n?0n:BigInt(n.toString(2).length);

// Deposit the low bits into the even positions of a word. At most 31
// source bits are used, so even the last multiplication of the stride fits.
function spread(lines,x,y,mask){
  lines.push('auto spreadBits = [](uint64_t v) {',
    '    v &= '+mask+'ULL;',
    '#if defined(__BMI2__) && defined(__x86_64__)',
    '    return __builtin_ia32_pdep_di(v, 0x5555555555555555ULL);',
    '#else');
  for(const [shift,bits] of [[16,'0000ffff0000ffff'],[8,'00ff00ff00ff00ff'],[4,'0f0f0f0f0f0f0f0f'],[2,'3333333333333333'],[1,'5555555555555555']]){
    if(mask>=1n<<BigInt(shift))lines.push('    v = (v | (v << '+shift+')) & 0x'+bits+'ULL;');
  }
  lines.push('    return v;','#endif','};');
  return 'spreadBits('+x+') | (spreadBits('+y+') << 1)';
}

// Recognize a complete bisection of [0,upper) on mid^power <= input.
// Each step keeps the greatest feasible integer and halves the width,
// rounding up. A sufficient trip count leaves a singleton. Use the top
// bits of the input as a bucket, then one exact integer comparison.
// Refuse unless both endpoints of EVERY bucket certify this correction.
function powerSearch(fn,env,emit,columns) {
  const [lo,hi,steps,loop,ret]=fn.body;
  if(fn.body.length!==5||loop.body.length!==3)return false;
  const [mid,cond,dec]=loop.body;
  const locals=[lo,hi,steps,mid];
  if(locals.some(d=>!plain(d)||d.k!=='var'||d.type!=='int'||d.declaration!=='int'||
        d.domain||d.nonzero||env.has(d.name))||new Set(locals.map(d=>d.name)).size!==4)return false;
  if(!matches(lo.e,0n)||!plain(hi.e)||hi.e.k!=='num'||!plain(steps.e)||steps.e.k!=='num'||
     !matches(loop.e,['>',steps.name,0n])||!matches(mid.e,['/',['+',lo.name,hi.name],2n])||
     !set(dec,steps.name,['-',steps.name,1n])||!matches(ret.e,lo.name))return false;
  const input=cond.e?.b?.name,v=env.get(input);
  if(!v||typeof v.lo!=='bigint'||typeof v.hi!=='bigint'||v.lo<0n||v.lo>v.hi||
     v.hi>4294967295n||!fn.params.some(p=>p.name===input))return false;
  let term=mid.name,power=1;
  while(power<6){
    term=['*',term,mid.name];
    ++power;
    if(branch(cond,['<=',term,input],1,1))break;
  }
  if(!branch(cond,['<=',term,input],1,1)||!set(cond.yes[0],lo.name,mid.name)||
     !set(cond.no[0],hi.name,mid.name))return false;
  const upper=hi.e.v,trips=steps.e.v,degree=BigInt(power);
  if(upper<2n||upper>65536n||trips<1n||trips>63n||upper>(1n<<trips)||
     upper**degree<=v.hi||upper**degree>MAX)return false;
  range(lo,0n,upper-1n);
  range(hi,1n,upper);
  range(mid,0n,upper-1n);
  range(steps,0n,trips);
  // In a batch, build the root a bit at a time without a table gather.
  // Every trial is at most 2^digits-1, including trials beyond upper.
  // A set bit is feasible iff some completion with that bit is feasible:
  // the zero suffix is the smallest such completion. Monotonicity of
  // nonnegative integer powers then gives exactly floor(input^(1/degree)).
  const digits=width(upper-1n);
  if(columns&&digits<=12n&&((1n<<digits)-1n)**degree<=4294967295n){
    emit('const uint32_t radicand = uint32_t('+v.id+');');
    emit('uint32_t root = 0;');
    for(let i=Number(digits)-1;i>=0;i--){
      const trial='candidate'+i;
      emit('const uint32_t '+trial+' = root | '+(1<<i)+'u;');
      emit('root = '+Array(power).fill(trial).join(' * ')+' <= radicand ? '+trial+' : root;');
    }
    emit('const int64_t foldResult = root;');
    return true;
  }
  // Bucket zero through 2^bits-1 use exact indices. Each subsequent
  // group of 2^(bits-1) indices discards one extra low bit.
  const bits=Math.max(2,Number(width(upper-1n)));
  const half=2**(bits-1),last=Number(v.hi);
  const shift=Math.max(0,Number(width(v.hi))-bits);
  const end=shift*half+Math.floor(last/2**shift);
  const bytes=upper<=256n?1:2;
  if((end+1)*bytes>16384)return false;
  const table=[];
  let root=0n;
  for(let j=0;j<=end;j++){
    const s=Math.max(0,Math.floor(j/half)-1);
    const first=(j-s*half)*2**s;
    const lastInBucket=Math.min(last,first+2**s-1);
    while((root+1n)**degree<=BigInt(first))root++;
    if(root**degree>BigInt(first)||(root+2n)**degree<=BigInt(lastInBucket))return false;
    table.push(root);
  }
  const word=upper**degree<=4294967295n?'uint32_t':'uint64_t';
  emit('static constexpr uint'+(bytes*8)+'_t powerBase[] = {'+table.join(',')+'};');
  emit('const uint32_t argPower = uint32_t('+v.id+');');
  emit('const unsigned bitCount = 32 - __builtin_clz(argPower | 1u);');
  emit('const unsigned drop = bitCount > '+bits+' ? bitCount - '+bits+' : 0;');
  emit('const uint32_t basePower = powerBase[(argPower >> drop) + drop * '+half+'u];');
  emit('const '+word+' nextPower = basePower + 1u;');
  emit('const int64_t foldResult = basePower + ('+Array(power).fill('nextPower').join(' * ')+' <= argPower);');
  return true;
}

module.exports=function bitloops(fn,env,line,lit,columns=false){
  const loop=fn.body.at(-2),ret=fn.body.at(-1);
  if(fn.service||fn.fields||fn.maybe||fn.externalIO||!plain(fn)||fn.type!=='int'||
     fn.params.some(p=>p.type!=='int'||!plain(p))||
     loop?.k!=='while'||!plain(loop)||!plain(ret)||ret.k!=='return'||
     fn.body.length<4||fn.body.length>7)return false;
  try{
    if(powerSearch(fn,env,line,columns))return true;
    const decl=new Map(),lines=[];
    const fresh=s=>plain(s)&&s.type==='int'&&!env.has(s.name)&&!decl.has(s.name);
    for(const d of fn.body.slice(0,-2)){
      need(fresh(d)&&d.k==='var');
      decl.set(d.name,d);
    }
    const unused=new Set(decl.keys());
    function bind(n,init,lo,hi){
      need(unused.delete(n)&&matches(decl.get(n).e,init));
      range(decl.get(n),lo,hi);
    }
    function input(n){
      const v=env.get(n);
      need(v&&!v.size&&typeof v.lo==='bigint'&&typeof v.hi==='bigint'&&v.lo>=0n&&v.lo<=v.hi&&v.hi<=MAX);
      return v;
    }
    function copy(n){
      const source=decl.get(n)?.e.name;
      need(matches(decl.get(n)?.e,source));
      return input(source);
    }
    function shift(s){
      const n=s.name,v=copy(n);
      need(set(s,n,half(n)));
      bind(n,decl.get(n).e.name,0n,v.hi);
      return v;
    }
    function temp(s,e,hi){
      need(fresh(s)&&(s.k==='var'||s.k==='let')&&matches(s.e,e));
      range(s,0n,hi);
    }
    const count=loop.e.a?.name,sum=ret.e.name,body=loop.body,last=body.at(-1);
    const [a,b,c]=body,inc=s=>set(s,sum,['+',sum,1n]);
    need(matches(loop.e,['>',count,0n])&&matches(ret.e,sum)&&body.length>=2&&body.length<=5);
    function finish(expr,hi){
      bind(sum,0n,0n,hi);
      need(!unused.size);
      range(fn,0n,hi);
      lines.push('const int64_t foldResult = int64_t('+expr+');');
      lines.forEach(line);
      return true;
    }
    // Dividing by 2^k consumes k bits. For x > 0 the iteration count
    // is ceil(width(x)/k), and the loop never runs when x is zero.
    const radix=last.e?.b?.v;
    if(body.length===2&&inc(a)&&typeof radix==='bigint'&&radix>=2n&&radix<=MAX&&
       !(radix&(radix-1n))&&set(last,count,['/',count,radix])){
      const v=copy(count),k=width(radix)-1n,digits=(width(v.hi)+k-1n)/k;
      bind(count,decl.get(count).e.name,0n,v.hi);
      if(digits<=2n){
        const one=v.lo>0n?'1':'('+v.id+' > 0)';
        return finish(one+(digits===2n?' + ('+v.id+' >= '+lit(radix)+')':''),digits);
      }
      const word=v.hi<=2147483647n?'uint32_t':'uint64_t';
      // For a strictly positive domain, the original input already
      // satisfies clz's nonzero precondition, even at the top of i64.
      if(v.lo>0n)lines.push(v.hi<=4294967295n?
        'const unsigned digitBits = 32u - __builtin_clz(uint32_t('+v.id+'));':
        'const unsigned digitBits = 64u - __builtin_clzll(uint64_t('+v.id+'));');
      // Otherwise 2*x+1 fits, is nonzero and has its top bit at width(x).
      else lines.push('const '+word+' digitWord = '+word+'('+v.id+') * 2u + 1u;',
        '#if defined(__clang__) && defined(__x86_64__)',
        word+' digitBits;',
        '__asm__("bsr{ %1, %0| %0, %1}" : "=r"(digitBits) : "r"(digitWord) : "cc");',
        '#else',
        'const unsigned digitBits = 63u - __builtin_clzll(digitWord);',
        '#endif');
      return finish(k===1n?'digitBits':'(digitBits + '+(k-1n)+'u) / '+k+'u',digits);
    }
    if(set(last,count,half(count))){
      const v=copy(count),bits=width(v.hi),x='uint64_t('+v.id+')';
      // An odd input exits before halving. Every nonzero value stored in
      // the loop remains positive, and there are at most width-1 increments.
      if(body.length===3&&branch(a,['==',bit(count),1n])&&inc(b)){
        const early=a.yes[0];
        need(plain(early)&&early.k==='return'&&matches(early.e,sum));
        bind(count,decl.get(count).e.name,v.lo===0n?0n:1n,v.hi);
        // The input guards prove nonzero for positive domains. Otherwise
        // keep the zero-trip case outside the intrinsic.
        const zeros=v.hi<=4294967295n?'__builtin_ctz(uint32_t('+v.id+'))':'__builtin_ctzll('+x+')';
        return finish(v.lo>0n?zeros:x+' ? '+zeros+' : 0',bits?bits-1n:0n);
      }
      bind(count,decl.get(count).e.name,0n,v.hi);
      if(body.length===2){
        need(branch(a,['==',bit(count),0n],1,1)&&set(a.yes[0],sum,0n)&&inc(a.no[0]));
        // After left alignment the initial ones become leading zeros of
        // the complement. At least one bit of padding is guaranteed.
        return finish(x+' ? __builtin_clzll(~('+x+' << __builtin_clzll('+x+'))) : 0',bits);
      }
      if(body.length===3&&branch(a,['==',bit(count),1n])){
        const n=b.name,m=copy(n);
        need(set(a.yes[0],sum,['+',sum,n])&&set(b,n,['*',n,2n]));
        bind(n,decl.get(n).e.name,m.lo,m.hi<<bits);
        return finish(m.id+' * '+v.id,m.hi*v.hi);
      }
      if(body.length===3&&branch(b,['!=',bit(count),bit(a.name)])&&inc(b.yes[0])){
        temp(a,half(count),v.hi/2n);
        return finish('__builtin_popcountll('+x+' ^ ('+x+' >> 1))',bits);
      }
      // The number of low-to-high 0 -> 1 transitions, counting an implicit
      // zero at the low end, equals the number of 1 -> 0 transitions.
      need(body.length===4&&branch(b,['>',a.name,c.name])&&inc(b.yes[0])&&set(c,c.name,a.name));
      temp(a,bit(count),1n);
      bind(c.name,0n,0n,1n);
      return finish('__builtin_popcountll('+x+' & ~('+x+' >> 1))',(bits+1n)/2n);
    }

    const steps=decl.get(count)?.e.v;
    need(typeof steps==='bigint'&&steps>=1n&&steps<=63n&&set(last,count,['-',count,1n]));
    bind(count,steps,0n,steps);
    const mask=(1n<<steps)-1n;
    if(body.length===3){
      // Greedy subtraction over descending powers of two returns a
      // quotient saturated at the largest representable steps-bit value.
      const left=a.e?.a?.name,divisor=a.e?.b?.a?.name,scale=b.name;
      const product=['*',divisor,scale],top=1n<<(steps-1n);
      need(branch(a,['>=',left,product],2)&&set(a.yes[0],left,['-',left,product])&&
           set(a.yes[1],sum,['+',sum,scale])&&set(b,scale,half(scale)));
      const x=copy(left),y=input(divisor);
      need(y.lo>0n&&y.hi*top<=MAX);
      bind(scale,top,0n,top);
      bind(left,decl.get(left).e.name,0n,x.hi);
      const q=x.hi<=4294967295n&&y.hi<=4294967295n?'uint32_t':'uint64_t';
      lines.push('const uint64_t quotientBits = '+q+'('+x.id+') / '+q+'('+y.id+');');
      const max=x.hi/y.lo;
      return max<=mask?finish('quotientBits',max):finish('quotientBits < '+lit(mask)+' ? quotientBits : '+lit(mask),mask);
    }
    need(body.length===4||body.length===5);
    const u=body.at(-3),v=body.at(-2),x=shift(u),y=shift(v);
    if(body.length===4){
      need(branch(a,['!=',bit(u.name),bit(v.name)])&&inc(a.yes[0]));
      return finish('__builtin_popcountll(('+x.id+' ^ '+y.id+') & '+lit(mask)+')',steps);
    }
    const stride=b.name,pair=['+',bit(u.name),['*',2n,bit(v.name)]];
    need(steps<=31n&&set(a,sum,['+',sum,['*',pair,stride]])&&set(b,stride,['*',stride,4n]));
    const end=1n<<(2n*steps);
    bind(stride,1n,1n,end);
    return finish(spread(lines,x.id,y.id,mask),end-1n);
  }catch(e){
    if(e===skip)return false;
    throw e;
  }
};
