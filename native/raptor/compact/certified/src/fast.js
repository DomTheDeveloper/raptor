'use strict';
const experimental=require('./experiments.js');
// Generate a checked machine-word path for pure finite programs over integers, arrays
// and text. Only declared local arrays allocate. The mathematical domain remains Z. False means "retry exactly".
// An array from outside arrives as a pointer to machine words and its length. The caller
// has seen that every element fits, so the elements need no test here.
// The caller's output slot is committed only on success. All speculative
// arithmetic and temporaries are local, so the GMP path can restart safely.
const Num=require('./numbers.js');
const RC=require('./perceus.js');
const Storage=require('./storage.js');
const MIN=-(1n<<63n), MAX=(1n<<63n)-1n, UMAX=(1n<<64n)-1n;
const retry=Symbol('not a scalar kernel');
// The largest square fitting int64_t is strictly smaller than INT64_MAX.
// This bound is used only after the multiplication has succeeded.
const squareRoot=3037000499n, largestSquare=squareRoot*squareRoot;
if(largestSquare>MAX||(squareRoot+1n)**2n<=MAX)throw Error('Invalid square bound');
const lower=(a,b)=>a<b?a:b, upper=(a,b)=>a>b?a:b;
const lit=n=>n===MIN?'INT64_MIN':n<0n?'(-INT64_C('+(-n)+'))':n>MAX?'UINT64_C('+n+')':'INT64_C('+n+')';
// A value is an int64_t, or a uint64_t if its range calls for one.
const fits=(lo,hi)=>lo>=MIN&&hi<=MAX,plain=(lo,hi)=>lo>=0n&&hi<=UMAX,big=v=>v.hi>MAX,word=v=>big(v)?'uint64_t':'int64_t';
const val=(id,lo=MIN,hi=MAX)=>({id,lo,hi});
const bounds=p=>{
 // low and high are proved by the checker too, for a variable whose range nobody wrote (tight.js).
 const lo=upper(upper(upper(MIN,p.domain?.[0]??MIN),p.floor??MIN),p.low??MIN),most=p.domain&&p.domain[0]>=0n?UMAX:MAX;
 return [lo,lower(lower(lower(most,p.domain?.[1]??most),p.ceiling??most),p.high??most)];
};
const scoped=(id,p)=>val(id,...bounds(p)),kind=p=>word(scoped('',p));
const requireIt=ok=>{if(!ok)throw retry};
const listed=p=>p.type!=='int';
// The smallest type that holds every element of an array, from the range that was proved for them.
function cell(s){
 if(s.type==='text'||s.type?.startsWith('text['))return {lo:0n,hi:255n,type:'uint8_t',bytes:1n};
 const [lo,hi]=s.cells?.domain||[MIN,MAX];
 for(const w of [8n,16n,32n,64n]){if(lo>=0n&&hi<1n<<w)return {lo,hi,type:'uint'+w+'_t',bytes:w/8n};if(lo>=-(1n<<w-1n)&&hi<1n<<w-1n)return {lo,hi,type:'int'+w+'_t',bytes:w/8n}}
 // A wider declaration can use the existing signed word ABI only on the
 // intersection of its domain and that ABI. Keep the *declared* bounds at
 // the input gate. The arbitrary-precision fallback needs full-width cells.
 return {lo:upper(lo,MIN),hi:lower(hi,MAX),type:'int64_t',bytes:8n,partial:true};
}

/* Two copies that a program need not make. hand: the list that the function returns lives where
   the caller wants the result. views: a part of an array, or a copy of it, that nobody changes
   while its source stays as it is, is only a place in that source. */
function handed(s){let from=null;const look=x=>{if(!x||typeof x!=='object')return;if(x.k==='index'&&x.name!=='$out')from??=x.name;for(const [k,v] of Object.entries(x))if(k!=='at')look(v)};look(s.body);return from}
function spare(fn,functions){
 const arrays=new Map(),changes=[],views=[],hands=new Map(),with_=[];let at=0;
 const change=name=>changes.push({name,at});
 const walk=x=>{
  if(Array.isArray(x))return x.forEach(walk);if(!x||typeof x!=='object')return;at++;
  const own=x.name;
  if(x.k==='array'){arrays.set(own,arrays.has(own)?null:{s:x});if(x.view)views.push({s:x,at})}
  if(x.k==='while'&&x.view)return;   // the copy itself
  if(x.k==='put'||x.k==='set')change(own);
  if(x.hands){const from=handed(x);if(from)hands.set(from,x);return}   // the loop that copies the result to its place
  if(x.k==='call'){
   const g=functions.find(g=>g.name===own),given=x.args.map(a=>a.name);
   g?.params.forEach((p,i)=>{if(p.changed)change(given[i])});if(given.includes('$out'))with_.push(given);
  }
  for(const [k,v] of Object.entries(x))if(v&&typeof v==='object'&&!['view','tells','keeps','domain','cells','decreases'].includes(k))walk(v);
 };
 walk(fn.body);
 const given=new Map(fn.params.filter(listed).map(p=>[p.name,p])),fine=new Map();
 for(const v of views){
  const me=v.s.name,from=v.s.view.from,source=arrays.get(from)||given.get(from);
  if(!arrays.get(me)||!source||from==='$out'||changes.some(c=>c.name===me))continue;
  // The part is made anew in each trip of a loop. So only a change further down reaches it.
  if(changes.some(c=>c.name===from&&c.at>v.at))continue;
  fine.set(v.s.view,me);
 }
 const out=fn.params.find(p=>p.out);let hand=null;
 if(out)for(const name of hands.keys()){
  const a=arrays.get(name);if(!a||fine.has(a.s.view)||[...fine.keys()].some(v=>v.from===name))continue;
  const c=cell(out),d=cell(a.s);
  if(a.s.exact<=out.exact&&d.lo>=c.lo&&d.hi<=c.hi&&!with_.some(g=>g.includes(name))){hand=name;break}
 }
 return {views:fine,hand};
}
// Lists live on a stack of addresses. To take one is an addition, and only the pages that it writes to cost memory.
const rooms=`#ifndef RAPTOR_ROOMS
#define RAPTOR_ROOMS
#include <sys/mman.h>
#include <cstddef>
#include <memory>
struct Rooms { char *top, *end; bool asked; };
static thread_local Rooms rooms;
struct RoomsBack { void *at; size_t size; ~RoomsBack() { if (at) munmap(at, size); } };
__attribute__((noinline)) static void openRooms() {
    static thread_local RoomsBack back;
    rooms.asked = true;
#ifndef __SANITIZE_ADDRESS__   // its checks need lists that lie apart
    for (int bits = sizeof(void *) > 4 ? 42 : 28; bits >= 26; bits -= 2) {
        const size_t size = size_t(1) << bits;
        void *at = mmap(nullptr, size, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0);
        if (at == MAP_FAILED) continue;
        back.at = at; back.size = size;
        rooms.top = static_cast<char *>(at); rooms.end = rooms.top + size;
        return;
    }
#endif
}
template<class T> struct Room {
    char *was; T *at;
    explicit Room(size_t n) {
        if (!rooms.asked) openRooms();
        was = rooms.top;
        // One page and one line further each time: lists of the same size do not compete for the same cache lines.
        const size_t need = (n*sizeof(T) + 4096 + 127) & ~size_t(63);
        if (size_t(rooms.end - was) > need) { at = reinterpret_cast<T *>(was); rooms.top = was + need; }
        else { at = new T[n]; was = nullptr; }
    }
    ~Room() { if (was) rooms.top = was; else delete[] at; }
    Room(const Room &) = delete; Room &operator=(const Room &) = delete;
};
#endif`;

function fast(functions,name='raptor_run',cli=false,probe=null,jumpInfo=null){
 const orbit=require('./orbit').compile(functions,name,probe,jumpInfo);
 if(orbit)return orbit;
 const ordinary=lowerWord(functions,name,cli,probe,null,jumpInfo);
 if(ordinary||functions.length<2)return ordinary;
 // A helper body may exceed its independent word ABI while its entire
 // call graph fits a width plan. Retry just the guarded entry with that
 // fully checked plan. Never emit an unresolved call to a skipped helper.
 const plan=require('./width.js').callPlan(functions);
 return plan?lowerWord([functions.at(-1)],name,cli,probe,plan):'';
}
function lowerWord(functions,name,cli,probe,entryPlan,jumpInfo=null,helpers=null,columns=false){
 try{
  requireIt(/^raptor_[A-Za-z0-9_]{1,32}$/.test(name)&&functions.length);
  const out=[columns?'// Private lane. The enclosing function validates all rows.':
    '// Checked scalar path. On false, retry the original call with GMP.',
             '#include <stdint.h>', '#include <algorithm>', '#include <vector>', '#include <memory>', '#include <utility>'];
  let roomy=false,saved=null;
  const defs=new Map();
  let serial=0,indent=0;
  const line=text=>out.push('    '.repeat(indent)+text);
  const open=text=>{line(text+' {');indent++};
  const close=()=>{indent--;line('}')};
  const fresh=()=> 'w'+serial++;
  const assign=(rhs,lo=MIN,hi=MAX)=>{
   const id=fresh();
   line('const '+word({hi})+' '+id+' = '+rhs+';');
   return val(id,lo,hi);
  };
  /* Every number on this path is the exact one, so a range that the checker proved holds
     here as well. Only two things are tested: input from outside, and the limits of the
     machine where a proof has none. */
  function contract(p,v,outside=false,cold=false){
   // If no machine value can satisfy the contract the entire specialization is useless.
   if(outside&&p.nonzero&&v.lo<=0n&&v.hi>=0n)line('if ('+v.id+' == 0) return false;');
   {
    const [l,h]=bounds(p);
    requireIt(l<=h);
    const lowest=[p.domain?.[0],p.floor,p.low].some(x=>x!=null&&x>=l),highest=[p.domain?.[1],p.ceiling,p.high].some(x=>x!=null&&x<=h);
    // Unsigned subtraction maps [l,h] to [0,h-l]. Values below
    // the lower bound wrap past the comparison limit.
    if(cold&&outside&&v.lo<l&&v.hi>h&&l>=0n&&h<=MAX){
      line('if (__builtin_expect(uint64_t('+v.id+') - '+l+'ULL > '+(h-l)+'ULL, 0)) return false;');
      return;
    }
    if(v.lo<l&&(outside||!lowest))line('if ('+v.id+' < '+lit(l)+') return false;');
    if(v.hi>h&&(outside||!highest))line('if ('+v.id+' > '+lit(h)+') return false;');
   }
  }
  /* A divisor that a loop never changes: one division gives v = (2^64 - 1) / m, and then
     each a / m is a product. q = a * v >> 64 is the quotient or one less (Fast.lean). */
  const inverses=new Map();let around=0;
  function inverse(b){
   const at=inverses.get(b.id);if(!at||at.depth>=around)return null;
   if(!at.id){at.id=fresh();out[at.line]='    '.repeat(at.indent)+'const uint64_t '+at.id+' = ~uint64_t(0) / uint64_t('+b.id+');'}
   return at.id;
  }
  // From here on b keeps its value. The line is filled in if a loop divides by it.
  const settled=v=>{if(v.lo>=1n&&v.hi<=MAX&&!/^\D*INT64_C/.test(v.id)){inverses.set(v.id,{depth:around,line:out.length,indent});out.push('')}return v};
  let even=null;   // the variables that the innermost loop changes in a way that no division depends on
  // Two numbers below 2^32 divide faster as such, and a program often has only those.
  const halved=(x,op,y,w)=>'((uint64_t('+x+') | uint64_t('+y+')) >> 32) == 0 ? int64_t(uint32_t('+x+') '+op+' uint32_t('+y+')) : int64_t('+w+x+') '+op+' '+w+y+'))';
  function binary(a,op,b){
   const x=a.id,y=b.id,raw=x+' '+op+' '+y,odd=big(a)||big(b),u=v=>big(v)?v.id:'uint64_t('+v.id+')';
   if(['==','!=','>','<','>=','<='].includes(op)){
    if(!odd)return assign(raw,0n,1n);
    return assign(a.lo>=0n&&b.lo>=0n?u(a)+' '+op+' '+u(b):'__int128('+x+') '+op+' __int128('+y+')',0n,1n);
   }
   if(op==='/'||op==='%'){
    if(b.lo<=0n&&b.hi>=0n)line('if ('+y+' == 0) return false;');
    if(odd){
     const m=upper(upper(-b.lo,b.hi)-1n,0n),ends=[-upper(-a.lo,a.hi),upper(-a.lo,a.hi)],whole=a.lo>=0n&&b.lo>=0n;
     const lo=whole?0n:op==='%'?a.lo>=0n?0n:-m:ends[0],hi=op==='%'?lower(upper(a.hi,0n),m):whole?a.hi:ends[1];
     if(whole)return assign(u(a)+' '+op+' '+u(b),lo,hi);
     const id=fresh();line('const __int128 '+id+' = __int128('+x+') '+op+' __int128('+y+');');
     if(!fits(lo,hi))line('if ('+id+' < INT64_MIN || '+id+' > INT64_MAX) return false;');
     return assign('int64_t('+id+')',upper(lo,MIN),lower(hi,MAX));
    }
    // Neither is negative: fewer bits and no sign make the division faster.
    if(a.lo>=0n&&b.lo>=0n){
     const lo=op==='/'&&b.hi>0n?a.lo/b.hi:0n,hi=op==='%'?lower(a.hi,upper(b.hi-1n,0n)):b.lo>0n?a.hi/b.lo:a.hi,fixed=b.lo===b.hi;
     const short=a.hi<1n<<32n&&b.hi<1n<<32n;
     // For a constant divisor, the low 64 product bits encode the
     // fractional part of a/d. Bound the reciprocal error for all a.
     if(op==='%'&&fixed&&b.lo>1n&&a.hi>=1n<<32n&&a.hi>=b.lo){
       const W=1n<<64n,d=b.lo,c=(W+d-1n)/d,delta=c*d-W;
       if(delta&&a.hi*delta<W)
         return assign('int64_t((__uint128_t(uint64_t('+x+') * '+c+'ULL) * uint64_t('+y+')) >> 64)',lo,hi);
     }
     if(!fixed&&short&&even&&b.lo>0n&&even(a,b)){
      // Below 2^32 the rounded quotient of two doubles never reaches the next integer (Fast.lean). The machine divides eight of these at once.
      const q=fresh();line('const int64_t '+q+' = int64_t(double('+x+') / double('+y+'));');
      return op==='/'?val(q,lo,hi):assign(x+' - '+q+' * '+y,lo,hi);
     }
     const v=!fixed&&!short&&b.lo>0n&&inverse(b);
     if(v){
      const q=fresh(),t=fresh(),u=fresh();
      line('const uint64_t '+q+' = uint64_t((unsigned __int128)(uint64_t('+x+')) * '+v+' >> 64), '+t+' = uint64_t('+x+') - '+q+' * uint64_t('+y+');');
      line('const bool '+u+' = '+t+' >= uint64_t('+y+');');
      return assign(op==='/'?'int64_t('+q+' + '+u+')':'int64_t('+u+' ? '+t+' - uint64_t('+y+') : '+t+')',lo,hi);
     }
     const w=short||fixed?short?'uint32_t(':'uint64_t(':null;
     return assign(w?'int64_t('+w+x+') '+op+' '+w+y+'))':halved(x,op,y,'uint64_t('),lo,hi);
    }
    // Both / and % are undefined in C++ at the signed minimum and -1.
    if(a.lo===MIN&&b.lo<=-1n&&b.hi>=-1n)
     line('if ('+x+' == INT64_MIN && '+y+' == -1) return false;');
    if(op==='%'){
     const m=upper(-b.lo,b.hi)-1n;
     return assign(b.lo===b.hi?raw:halved(x,op,y,'int64_t('),a.lo>=0n?0n:-m,a.hi<=0n?0n:m);
    }
    if(b.lo===b.hi&&b.lo!==0n){
     const p=a.lo/b.lo,q=a.hi/b.lo;
     // The guard above excludes INT64_MIN / -1. Including 2^63 here
     // would reinterpret negative quotients as unsigned downstream.
     return assign(raw,lower(p,q),lower(MAX,upper(p,q)));
    }
    return assign(halved(x,op,y,'int64_t('));
   }
   let lo,hi,kind;
   switch(op){
    case '+':kind='add';lo=a.lo+b.lo;hi=a.hi+b.hi;break;
    case '-':kind='sub';lo=a.lo-b.hi;hi=a.hi-b.lo;break;
    case '*':{
     kind='mul';
     const ends=[a.lo*b.lo,a.hi*b.hi,a.lo*b.hi,a.hi*b.lo];
     lo=a.id===b.id?0n:ends.reduce(lower);
     hi=ends.reduce(upper);break;
    }
    default:throw retry;
   }
   // Every fact describes only successful machine executions. A checked
   // operation narrows the result to its intersection with INT64_MIN..MAX.
   if(fits(lo,hi)&&!odd)return assign(raw,lo,hi);
   // The result fits, so counting modulo 2 to the 64 finds it.
   if(fits(lo,hi)||plain(lo,hi))return assign((fits(lo,hi)?'int64_t(':'(')+u(a)+' '+op+' '+u(b)+')',lo,hi);
   const id=fresh();
   if(odd&&(op!=='-'||!big(b))&&hi>0n){
    line('uint64_t '+id+';');line('if (__builtin_'+kind+'_overflow('+x+', '+y+', &'+id+')) return false;');
    return val(id,upper(lo,0n),lower(hi,UMAX));
   }
   line('int64_t '+id+';');
   line('if (__builtin_'+kind+'_overflow('+x+', '+y+', &'+id+')) return false;');
   if(lo>MAX||hi<MIN)return val(id);
   const cap=op==='*'&&x===y?largestSquare:MAX;
   return val(id,upper(lo,MIN),lower(hi,cap));
  }
  // Proved by the checker. Skip the test when this path's own range agrees.
  function inside(a,i){
   if(i.lo<0n||i.hi>=a.size.lo)line('if (uint64_t('+i.id+') >= '+(a.size.lo===a.size.hi?a.size.lo+'u':'uint64_t('+a.size.id+')')+') return false;');
  }
  // The source checker proved the value fits the source element type.
  // An unbounded int or a wider declaration may still exceed int64_t.
  // A machine temporary can exceed it only when it is uint64_t.
  function stored(a,v){
   requireIt(a.lo<=a.hi);
   if(a.hi<=MAX&&v.hi>MAX)line('if ('+v.id+' > INT64_MAX) return false;');
  }
  // An array on its way into a function: where it starts, and its length if the function has to ask.
  function lend(e,p,env){
   requireIt(e.k==='name'||e.k==='part');let a=env.get(e.name);const c=cell(p);
   // A list: its array, and as many elements as it has now.
   if(e.k==='part'){requireIt(a?.size);const n=env.get(e.top);requireIt(n&&n.lo>=0n&&n.hi<=a.size.hi);a={...a,size:n}}
   // An element beyond INT64_MAX needs a reader that expects one.
   requireIt(a?.size&&!a.packed&&(a.hi<=MAX||c.hi>MAX)&&(!p.exact||a.size.lo===BigInt(p.exact))&&(!p.changed||a.own));
   return p.exact?[a.id]:[a.id,a.size.id];
  }
  /* A number that wraps or is clamped, as numbers.js wrote it. The machine wraps by
     itself: the low bits of a sum, difference or product depend only on the low bits
     of its parts. Null if this is some other form. */
  function sized(e,env){
   const x=Num.core(e),f=x.within;if(!f||x===e)return null;
   const n=f.hi-f.lo+1n,w=n.toString(2).length-1;
   if(1n<<BigInt(w)!==n||w>64||f.lo!==0n&&f.lo!==-n/2n)return null;
   const {within,...inner}=x,sum=inner.k==='binary'&&['+','-','*'].includes(inner.op);
   if(f.how==='wrap'){
    let v;
    if(sum){const a=expr(inner.a,env),b=expr(inner.b,env);v='uint64_t('+a.id+') '+inner.op+' uint64_t('+b.id+')'}
    else v=expr(inner,env).id;
    const native=[8,16,32,64].includes(w)?(f.lo?'int':'uint')+w+'_t':null;if(!native)return null;
    return assign(native+'('+v+')',f.lo,f.hi);
   }
   if(w!==64||!sum)return null;
   const a=expr(inner.a,env),b=expr(inner.b,env),id=fresh(),name={'+':'add','-':'sub','*':'mul'}[inner.op];
   const far=!f.lo?inner.op==='-'?lit(f.lo):lit(f.hi):inner.op==='*'?'(('+a.id+' < 0) == ('+b.id+' < 0) ? '+lit(f.hi)+' : '+lit(f.lo)+')':'('+a.id+' < 0 ? '+lit(f.lo)+' : '+lit(f.hi)+')';
   if(big(a)&&f.lo||big(b)&&f.lo||!f.lo&&(a.lo<0n||b.lo<0n))return null;
   line((f.lo?'int64_t ':'uint64_t ')+id+';');line('if (__builtin_'+name+'_overflow('+a.id+', '+b.id+', &'+id+')) '+id+' = '+far+';');
   return val(id,f.lo,f.hi);
  }
  function expr(e,env,outs=null){
   if(e.wraps){const at=out.length,v=sized(e,env);if(v)return v;out.length=at}
   switch(e.k){
    case 'num':requireIt(fits(e.v,e.v)||plain(e.v,e.v));return val(lit(e.v),e.v,e.v);
    case 'name':requireIt(env.has(e.name)&&!env.get(e.name).size);return env.get(e.name);
    case 'logic':{
     const id=fresh(),a=expr(e.a,env);
     line('int64_t '+id+' = '+a.id+';');
     open('if ('+(e.op==='and'?'':'!')+id+')');line(id+' = '+expr(e.b,env).id+';');close();
     return val(id,0n,1n);
    }
    case 'index':{
     const a=env.get(e.name);requireIt(a?.size);
     const i=expr(e.index,env);inside(a,i);
     if(a.room)line('if (size_t('+i.id+') >= '+a.id+'.size()) return false;');
     return assign(a.packed?Storage.read(a.packed,i.id,lit):a.id+'[size_t('+i.id+')]',a.lo,a.hi);
    }
    case 'binary':{
     // For an exact integer difference, (x - y) cmp 0 iff x cmp y.
     // Comparing directly preserves evaluation order and avoids unsigned
     // underflow when the mathematical difference would be negative.
     if (e.b.k==='num' && e.b.v===0n && ['==','!=','<','<=','>','>='].includes(e.op) &&
         e.a.k==='binary' && e.a.op==='-' &&
         !e.a.wraps && !e.a.flow && !e.a.within && !e.a.num &&
         !e.wraps && !e.flow && !e.within && !e.num)
      return binary(expr(e.a.a,env),e.op,expr(e.a.b,env));
     // ((a % m) + m) % m = r < 0 ? r + m : r, with r = a % m.
     // For m > 0, |r| < m. Addition occurs only when -m < r < 0.
     // The original expression uses exact integers, so its discarded
     // intermediate r+m need not fit a machine word when r >= 0.
     const m=e.b.k==='num'?e.b.v:0n,two=m>0n&&m<=MAX&&(m&m-1n)===0n;
     const rest=x=>x.k==='binary'&&x.op==='%'&&x.b.k==='num'&&x.b.v===m&&x.a.k==='binary'&&x.a.op==='+'&&
        x.a.b.k==='num'&&x.a.b.v===m&&x.a.a.k==='binary'&&x.a.a.op==='%'&&x.a.a.b.k==='num'&&x.a.a.b.v===m?x.a.a.a:null;
     // For a power of two, that is a mask, and (a - that) / m is an arithmetic shift.
     if(two&&e.op==='/'&&e.a.k==='binary'&&e.a.op==='-'&&e.a.a.k==='name'&&rest(e.a.b)?.name===e.a.a.name&&rest(e.a.b).k==='name'){
      const a=expr(e.a.a,env),n=m.toString(2).length-1;return assign(a.id+' >> '+n,a.lo>>BigInt(n),a.hi>>BigInt(n));
     }
     if(m>0n&&m<=MAX&&rest(e)){
      if(two){const a=expr(e.a.a.a,env);return assign('int64_t('+a.id+' & '+lit(m-1n)+')',0n,m-1n)}
      const r=expr(e.a.a,env);
      if(r.lo>=0n)return r;
      return assign(r.id+' < 0 ? '+r.id+' + '+lit(m)+' : '+r.id,0n,m-1n);
     }
     return binary(expr(e.a,env),e.op,expr(e.b,env));
    }
    case 'call':{
     if(e.name==='len'){const a=e.args[0].k==='name'&&env.get(e.args[0].name);requireIt(a?.size);return a.size}
     const f=functions.find(f=>f.name===e.name);
     const args=e.args.map((x,i)=>f&&listed(f.params[i])?{ids:lend(x,f.params[i],env)}:expr(x,env)),ids=args.flatMap(x=>x.ids||[x.id]);
     if((e.name==='min'||e.name==='max')&&args.some(big)){
      const [a,b]=args,select=e.name==='min'?lower:upper,lo=select(a.lo,b.lo),hi=select(a.hi,b.hi),t=word({hi});
      requireIt(fits(lo,hi)||plain(lo,hi));
      return assign(binary(a,e.name==='min'?'<':'>',b).id+' ? '+t+'('+a.id+') : '+t+'('+b.id+')',lo,hi);
     }
     if(e.name==='min'||e.name==='max'){
      const select=e.name==='min'?lower:upper;
      return assign('std::'+e.name+'<int64_t>('+ids.join(', ')+')',
       select(args[0].lo,args[1].lo),select(args[0].hi,args[1].hi));
     }
     if(e.name==='bits'||e.name==='sbits'){
      const x=ids[0],id=fresh();
      line('const uint64_t '+id+' = '+x+' < 0 ? ~uint64_t('+x+') : uint64_t('+x+');');
      const sign=e.name==='bits'?'('+x+' < 0)':'1';
      return assign(id+' ? (64 - __builtin_clzll('+id+') + '+sign+') : 1',1n,65n);
     }
     const callee=defs.get(e.name);
     requireIt(callee);
     f.params.forEach((p,i)=>{if(!listed(p)&&(big(args[i])||kind(p)==='uint64_t'))contract(p,args[i])});
     // Functions without a halting proof share one count of steps.
     if(f.service){if(e.name===current.name)line(step);ids.push('fuel','spent')}
     if(outs){line('if (!'+callee+'('+[...ids,...outs.map(x=>'&'+x)].join(', ')+')) return false;');return null}
     const id=fresh();
     line(kind(f)+' '+id+';');
     line('if (!'+callee+'('+[...ids,'&'+id].join(', ')+')) return false;');
     return scoped(id,f);
    }
    default:throw retry;
   }
  }
  /* if x % 2 == 0: x = x / 2, else: x = 3 * x + 1. The machine cannot guess such a test, so
     compute both values and take one. A test for overflow counts only for the one taken. */
  function chosen(s,env,test,fn){
   const has=(x,f)=>!!x&&typeof x==='object'&&(f(x)||Object.values(x).some(y=>typeof y==='object'&&has(y,f)));
   if(!has(s.e,x=>x.k==='binary'&&x.op==='%')||s.yes.length!==1||s.no.length>1)return false;
   const arms=[s.yes[0],s.no[0]],target=env.get(arms[0].name);let size=0;
   const easy=e=>e.k==='num'||e.k==='name'&&!env.get(e.name)?.size||e.k==='binary'&&++size<7&&!e.wraps&&!e.flow&&(['+','-','*'].includes(e.op)||e.op==='/'&&e.b.k==='num'&&e.b.v>0n)&&easy(e.a)&&easy(e.b);
   if(!target||target.size||arms.some(a=>a&&(a.k!=='set'||a.name!==arms[0].name||a.wraps||a.flow||a.num||!easy(a.e))))return false;
   const from=out.length,bad=[[],[]],values=arms.map((a,i)=>{
    const at=out.length,v=a?expr(a.e,env):target;if(a)contract(target.decl,v);
    for(let j=at;j<out.length;j++){const m=/^(\s*)if \((.*)\) return false;$/.exec(out[j]);if(m){const b=fresh();bad[i].push(b);out[j]=m[1]+'const bool '+b+' = '+m[2]+';'}else if(!/^\s*(const )?u?int64_t \w+( = .*)?;$/.test(out[j]))return null}
    return v;
   });
   if(values.includes(null)){out.length=from;return false}
   const any=xs=>xs.length>1?'('+xs.join(' | ')+')':xs[0];
   if(bad[0].length&&bad[1].length)line('if ('+test.id+' ? '+any(bad[0])+' : '+any(bad[1])+') return false;');
   else if(bad[0].length)line('if ('+test.id+' & '+any(bad[0])+') return false;');
   else if(bad[1].length)line('if (('+test.id+' ^ 1) & '+any(bad[1])+') return false;');
   line(target.id+' = '+test.id+' ? '+values[0].id+' : '+values[1].id+';');
   return true;
  }
  /* May the divisions of this loop go side by side? Then nothing that they need comes from
     the trip before, apart from counters. The loop has no calls, no loops inside and no
     way out but its test. Returns a test for two operands. */
  function steady(s,env){
   if(s.k==='while'&&current.service)return null;
   const moved=new Set();let plain=true;
   const look=x=>{if(Array.isArray(x))return x.forEach(look);if(!x||typeof x!=='object')return;
    if(x.k==='call'&&!['min','max','len'].includes(x.name)||['while','for','forever','return','put','array','unpack'].includes(x.k)||x.wraps)plain=false;
    for(const [k,v] of Object.entries(x))if(k!=='line'&&v&&typeof v==='object')look(v)};
   look(s.body);if(!plain)return null;
   const walk=body=>{for(const x of body)if(x.k==='set'){const e=x.e;if(!(e.k==='binary'&&['+','-'].includes(e.op)&&e.a.k==='name'&&e.a.name===x.name&&e.b.k==='num'))moved.add(x.name)}else if(x.k==='if'){for(const y of [...x.yes,...x.no])if(y.k==='set')moved.add(y.name);walk(x.yes);walk(x.no)}};
   walk(s.body);
   // A let of this trip counts if all that it is made of does.
   const lets=new Map();for(const x of s.body)if(x.k==='let')lets.set(x.name,x.e);
   const still=e=>e.k==='num'||e.k==='name'&&(lets.has(e.name)?still(lets.get(e.name)):e.name===s.name||env.has(e.name)&&!moved.has(e.name))||e.k==='binary'&&['+','-','*'].includes(e.op)&&still(e.a)&&still(e.b);
   const names=new Map([...env].map(([n,v])=>[v.id,n]));
   return (a,b)=>[a,b].every(v=>{const n=v.decl?.k==='let'?v.decl.name:names.get(v.id);return n!==undefined&&still({k:'name',name:n})});
  }
  // A spent step limit is an answer, unlike the other reasons to return false.
  const step='if (fuel-- == 0) { *spent = true; return false; }';
  let state,current,storage;
  // Scalar arguments are passed by value. The only local rebinding in
  // this lowering is a set, including those later folded into selects.
  // Collect all writes before reading any initializer. Reused names in
  // disjoint scopes conservatively disable the optimization.
  const writes=new Set();
  function collectWrites(stmts){
   for(const s of stmts){
    if(s.k==='set')writes.add(s.name);
    if(s.k==='if'){collectWrites(s.yes);collectWrites(s.no)}
    if(['for','while','forever'].includes(s.k))collectWrites(s.body);
   }
  }
  function block(stmts,scope,fn,slots=null,linear=false){
   const env=new Map(scope);
   for(const s of stmts){
    if(RC.emitOp(s,env,fresh,line))continue;
    switch(s.k){
     case 'while':{
      if(saved.views.has(s.view)||s.hands&&handed(s)===saved.hand)break;   // nothing to copy
      if(jumpInfo?.early&&require('./affine-tree')(s,env,fresh,line,fn))break;
      if(jumpInfo?.early&&require('./dense-dot')(s,env,fresh,line,fn))break;
      if(jumpInfo?.early&&require('./masked-min')(s,env,fresh,line,fn))break;
      if(jumpInfo?.early&&require('./affine-stream')(s,env,fresh,line,fn))break;
      const narrowed=jumpInfo?.early&&require('./norm-loop')(s,env,line);
      open('for (;;)');around++;const outer=even;even=steady(s,env);
      const test=expr(s.e,env);
      line('if (!'+test.id+') break;');
      if(fn.service)line(step);
      const finish=jumpInfo?.early&&(require('./repeat-counts')(s,env,fresh,line,fn,functions)||
        require('./repeat-scan')(s,env,fresh,line));
      block(s.body,narrowed||env,fn,null,!!narrowed);
      if(finish)finish();
      close();around--;even=outer;
      break;
     }
     case 'forever':{open('for (;;)');around++;const outer=even;even=null;if(fn.service)line(step);block(s.body,env,fn);close();around--;even=outer;break}
     case 'for':{
      if(s.hands&&handed(s)===saved.hand)break;
      if(s.from){
       const a=env.get(s.from),idx=fresh();requireIt(a?.size);
       open('for (int64_t '+idx+' = 0; '+idx+' < '+a.size.id+'; ++'+idx+')');around++;const outer=even;even=steady(s,env);
       const value=a.packed?Storage.read(a.packed,idx,lit):a.id+'['+idx+']';
       block(s.body,new Map(env).set(s.name,assign(value,a.lo,a.hi)),fn);
       close();around--;even=outer;break;
      }
      requireIt(Number.isSafeInteger(s.count)&&s.count>=0);
      if(s.count===0)break;
      const lo=BigInt(s.start),hi=lo+BigInt(s.count)-1n;
      requireIt(fits(lo,hi));
      if(require('./storagefold.js')(s,env,fresh,line,lit,fn))break;
      const batch=jumpInfo?.early&&require('./norm-batch')(s,env,functions,line,expr,lit);
      const idx=fresh();
      open('for (int64_t '+idx+' = 0; '+idx+' < '+s.count+'; ++'+idx+')');around++;const outer=even;even=steady(s,env);
      const index=assign(lit(lo)+' + '+idx,lo,hi);
      block(s.body,new Map(env).set(s.name,index),fn);
      close();around--;even=outer;
      if(batch)line('#endif');
      break;
     }
     case 'if':{
      const test=expr(s.e,env);
      if(chosen(s,env,test,fn))break;
      open('if ('+test.id+')');block(s.yes,env,fn);close();
      if(s.no.length){open('else');block(s.no,env,fn);close()}
      break;
     }
     case 'let':case 'var':{
      if(s.act){expr(s.e,env);break}   // nobody asks for the result
      const v=expr(s.e,env);contract(s,v);
      const id=fresh(),immutable=s.k==='let'||
        (s.type==='int'&&!writes.has(s.name)&&kind(s)===word(v));
      line((immutable?'const '+word(v):kind(s))+' '+id+' = '+v.id+';');
      // A mutable variable's initializer may cease to describe it on any
      // subsequent path. Its declared contract holds after every assignment.
      env.set(s.name,{...(immutable?settled(val(id,v.lo,v.hi)):scoped(id,s)),decl:s});break;
     }
     case 'unpack':{
      const f=functions.find(f=>f.name===s.e.name);
      const ids=s.names.map((_,i)=>{const id=fresh();line(kind(f.fields[i])+' '+id+';');return id});
      expr(s.e,env,ids);
      s.names.forEach((name,i)=>env.set(name,scoped(ids[i],f.fields[i])));break;
     }
     case 'array':{
      const c=cell(s);
      requireIt(c.lo<=c.hi);
      if(saved.views.has(s.view)){
       const from=env.get(s.view.from),id=fresh(),n=fresh(),lo=expr(s.view.lo,env),stop=expr(s.view.stop,env);requireIt(from?.size&&!from.packed&&from.hi<=c.hi);
       line('if ('+lo.id+' < 0 || uint64_t('+stop.id+') > uint64_t('+from.size.id+')) return false;');
       line('const int64_t '+n+' = '+lo.id+' < '+stop.id+' ? '+stop.id+' - '+lo.id+' : 0;');
       line('const '+from.type+' *const '+id+' = '+from.id+' + ('+n+' ? size_t('+lo.id+') : 0);');
       env.set(s.name,{id,size:val(n,0n,BigInt(s.exact)),own:false,type:from.type,bytes:from.bytes,lo:upper(from.lo,c.lo),hi:lower(from.hi,c.hi)});break;
      }
      if(saved.hand===s.name){
       const to=env.get('$out'),v=expr(s.e,env);
       if(!s.blank)stored(c,v);
       if(!s.blank)line('std::fill_n('+to.id+', '+s.exact+', '+to.type+'('+v.id+'));');
       env.set(s.name,{...to,size:val(lit(BigInt(s.exact)),BigInt(s.exact),BigInt(s.exact)),lo:cell(s).lo,hi:cell(s).hi});break;
      }
      const v=expr(s.e,env),packed=storage.get(s);
      if(!s.blank)stored(c,v);
      if(packed){
       const id=Storage.declare(packed,v.id,fn.deep,fresh,line,lit),n=BigInt(s.exact);
       env.set(s.name,{id,size:val(lit(n),n,n),own:true,...c,packed});
       break;
      }
      const id=fresh();
      if(slots?.has(s)){
       // Keep the original owner alive. Reset the logical size and
       // element bounds, and perform the new declaration's initializer.
       const owner=env.get(slots.get(s)),n=BigInt(s.exact);
       requireIt(owner?.own&&owner.type===c.type&&owner.size.lo>=n&&!owner.owner);
       line(c.type+' *const '+id+' = '+owner.id+'; // reuse local storage');
       if(!s.blank)line('std::fill_n('+id+', '+s.exact+', '+c.type+'('+v.id+'));');
       env.set(s.name,{id,size:val(lit(n),n,n),own:true,...c});
       break;
      }
      if(s.rc){
       const storage='std::vector<'+c.type+'>',n=BigInt(s.exact);
       line('auto '+id+' = std::make_shared<'+storage+'>('+(s.grows?'':s.exact+', '+c.type+'('+v.id+')')+');');
       env.set(s.name,{id:'(*'+id+')',owner:id,storage,room:s.grows&&s.exact,size:val(lit(n),n,n),own:true,...c});
       break;
      }
      // Nobody reads a place of a blank array before something is there. So it is left as it is, and a list costs what it holds.
      // A small array lives in the frame, which costs no allocation. A recursive function keeps its frames small.
      if(jumpInfo?.early&&s.exact>0&&BigInt(s.exact)*c.bytes>1024n){
       // One non-recursive CLI invocation. Each declaration has its own
       // aligned zero-fill area. Loops and helper calls reinitialize it.
       jumpInfo.bytes+=Number(BigInt(s.exact)*c.bytes);
       line('alignas(64) static '+c.type+' '+id+'['+s.exact+'];');
       if(!s.blank && !(fn===functions.at(-1)&&around===0&&!again(fn)&&s.e?.k==='num'&&s.e.v===0n))
        line('early_fill('+id+', '+s.exact+', '+c.type+'('+v.id+'));');
      }
      else if(!fn.deep&&BigInt(s.exact)*c.bytes<=1024n&&s.exact>0){line(c.type+' '+id+'['+s.exact+'];');if(!s.blank)line('std::fill_n('+id+', '+s.exact+', '+c.type+'('+v.id+'));')}
      else if(s.blank){const own=fresh();roomy=true;line('const Room<'+c.type+'> '+own+'('+s.exact+');');line(c.type+' *const '+id+' = '+own+'.at;')}
      else{const own=fresh();line('std::vector<'+c.type+'> '+own+'('+s.exact+', '+c.type+'('+v.id+'));');line(c.type+' *const '+id+' = '+own+'.data();')}
      env.set(s.name,{id,size:val(lit(BigInt(s.exact)),BigInt(s.exact),BigInt(s.exact)),own:true,...c});break;
     }
     case 'put':{
      const a=env.get(s.name),v=expr(s.e,env),i=expr(s.index,env);
      requireIt(a?.own);inside(a,i);stored(a,v);
      RC.writable(s,env,line);
      if(a.packed){Storage.write(a.packed,i.id,v.id,line,lit);break}
      if(a.room)line('if (size_t('+i.id+') >= '+a.id+'.size()) '+a.id+'.resize(size_t('+i.id+') + 1);');
      line(a.id+'[size_t('+i.id+')] = '+a.type+'('+v.id+');');break;
     }
     case 'set':{
      const target=env.get(s.name);
      requireIt(target&&target.decl&&target.decl.k==='var');
      const v=expr(s.e,env);contract(target.decl,v);
      line(target.id+' = '+v.id+';');
      if(linear)env.set(s.name,{...target,lo:v.lo,hi:v.hi});
      break;
     }
     case 'return':{
      // A check that this path could not leave out. The exact version runs again and says what happened.
      if(s.e.k==='call'&&s.e.name==='error'&&s.e.check){line('return false;');break}
      if(s.e.k==='call'&&s.e.name===fn.name){
       // Hold every new value before writing the parameters.
       // An array stays the one that it is.
       const next=s.e.args.map((e,i)=>{if(listed(fn.params[i])){requireIt(e.k==='name'&&e.name===fn.params[i].name);return null}const v=expr(e,env);return assign(v.id,v.lo,v.hi)});
       next.forEach((v,i)=>v&&contract(fn.params[i],v));
       if(fn.service)line(step);next.forEach((v,i)=>v&&line(state[i]+' = '+v.id+';'));
       line('goto again;');break;
      }
      if(fn.fields){
       s.e.args.forEach((x,i)=>{const v=expr(x,env);contract(fn.fields[i],v);line('*out'+i+' = '+v.id+';')});
       line('return true;');break;
      }
      const v=expr(s.e,env);contract(fn,v);
      line('*out = '+v.id+';');line('return true;');break;
     }
     default:throw retry;
    }
   }
  }
  // Does it start over with other arguments? Then its inputs change.
  const again=fn=>{let yes=false;const look=x=>{if(Array.isArray(x))return x.forEach(look);if(!x||typeof x!=='object')return;if(x.k==='return'&&x.e?.k==='call'&&x.e.name===fn.name)yes=true;for(const v of Object.values(x))if(v&&typeof v==='object')look(v)};look(fn.body);return yes};
  for(const fn of functions){
   inverses.clear();around=0;even=null;
   current=fn;saved=spare(fn,functions);const main=fn===functions.at(-1);
   requireIt(!fn.unit&&!fn.maybe&&(fn.type==='int'||fn.fields));
   requireIt(fn.params.every(p=>p.type==='int'||/^(int|text)\[\d+\]$|^text$/.test(p.type)));
   const env=new Map(),params=fn.params.map(()=>fresh());
   const ident=main?name+'_try':name+'_try_h'+defs.size;
   // The elements of an array keep the type that they have where they come from.
   const lists=main?[]:fn.params.flatMap((p,i)=>listed(p)?['class T'+i]:[]);if(lists.length)line('template<'+lists.join(', ')+'>');
   const input=(id,i)=>{const p=fn.params[i];return !listed(p)?[kind(p)+' '+id]:[(p.changed?'':'const ')+(main?cell(p).type:'T'+i)+' *'+id,...p.exact?[]:['int64_t '+id+'n']]};
   open('static inline bool '+ident+'('+[...params.flatMap(input),...(fn.service?['uint64_t '+(main&&!fn.deep?'':'&')+'fuel','bool* spent']:[]),...(fn.fields?fn.fields.map((f,i)=>kind(f)+'* out'+i):[kind(fn)+'* out'])].join(', ')+')');
   if(!fn.fields)line('if (!out) return false;');
   // For small scalar leaves keep input rejection off the hot path.
   const cold=main&&!fn.service&&!fn.fields&&fn.params.length===2&&
     fn.params.every(p=>p.type==='int')&&fn.body.length<=8&&
     fn.body.every(s=>!s.body);
   // A decision tree with identical argument ranges can reject once
   // on the larger of two unsigned offsets.
   const [lo,hi]=fn.params.length===2?bounds(fn.params[0]):[0n,0n];
   const span=cold&&require('./arithfold.js').spanRadix(fn,bounds);
   const earlySpan=!columns&&experimental.span&&span;
   if(earlySpan){
     // [span,hi] is the nonempty first interval. In the other arm,
     // check the full original range before returning the empty result.
     // Check the second input on both paths, including the early exit.
     contract(fn.params[1],val(params[1]),true,true);
     open('if (__builtin_expect(uint64_t('+params[0]+') - '+span+'ULL > '+(hi-span)+'ULL, 0))');
     contract(fn.params[0],val(params[0]),true,true);
     line('*out = 0; return true;');
     close();
   }
   // A short periodic sum or weighted mix benefits from the same
   // combined range check as a decision tree. Never drop a hole at zero.
   const first=fn.body[0],mod=first?.e?.op==='%'&&first.e.b?.v;
   const periodic=mod>0n&&(mod&(mod-1n))!==0n&&first.k==='var'&&fn.body.length<=4&&
     ['+','-'].includes(fn.body.at(-1).e?.op)&&fn.body.slice(1,-1).every(s=>s.k==='if'||s.e?.op==='%');
   const mix=mod>0n&&fn.body.length===4&&fn.body.at(-1).k==='return'&&
     fn.body.slice(0,-1).every(s=>s.k==='var'&&s.e?.op==='%'&&s.e.b?.v===mod);
   // Tiny counted shifts and short arithmetic leaves can also share a
   // guard. Match only the argument contract here, never the result.
   const shiftLoop=main&&!fn.service&&!fn.fields&&fn.params.length===2&&
     fn.params.every(p=>p.type==='int')&&fn.body.length===4&&fn.body[2]?.k==='while'&&
     fn.body[2].body.at(-1)?.e?.op==='/'&&fn.body[2].body.at(-1).e.b?.v===2n;
   const shortSum=fn.body.length===2&&first?.k==='var'&&first.e?.op==='+'&&fn.body[1]?.k==='return';
   const clamped=mod>0n&&fn.body.length===4&&fn.body[1]?.e?.op==='%'&&
     fn.body[1].e.b?.v===mod&&fn.body[2]?.k==='if'&&fn.body[3]?.k==='return';
   const paired=!columns&&!earlySpan&&(cold||shiftLoop)&&lo>=0n&&hi<MAX&&lo<=hi&&
     (span||clamped||shiftLoop||shortSum||periodic||mix||first?.k==='if'||first?.k==='return')&&fn.params.every(p=>!p.nonzero&&bounds(p)[0]===lo&&bounds(p)[1]===hi);
   const directPair=paired&&fn.body[0].k==='return';
   if(paired){
     if(directPair)line('#if defined(__clang__) && defined(__x86_64__) && (defined(__tune_znver4__) || (defined(__tune_corei7__) && defined(__AVX512VNNI__)))');
     line('const uint64_t offset0 = uint64_t('+params[0]+') - '+lo+'ULL;');
     line('const uint64_t offset1 = uint64_t('+params[1]+') - '+lo+'ULL;');
     // In a single-expression leaf, keep the rejection path separate
     // so if-conversion need not chain two data-dependent selections.
     if(periodic||mix||shortSum||first.k==='return'){
       open('if (__builtin_expect((offset0 > offset1 ? offset0 : offset1) > '+(hi-lo)+'ULL, 0))');
       line('__asm__ __volatile__("");');
       line('return false;');close();
     }else line('if ((offset0 > offset1 ? offset0 : offset1) > '+(hi-lo)+'ULL) return false;');
   }
   if(directPair)line('#else');
   const inputChecks=new Map();
   fn.params.forEach((p,i)=>{
    if(listed(p)){
     const most=p.exact?BigInt(p.exact):p.type==='text'?MAX:BigInt(p.type.match(/\d+/)[0]),{type,...c}=cell(p);
     requireIt(c.lo<=c.hi);
     env.set(p.name,{id:params[i],size:p.exact?val(lit(most),most,most):val(params[i]+'n',0n,most),...c,type:main?type:'T'+i,own:!!p.changed});return;
    }
    const start=out.length;
    if(!columns&&(!paired||directPair)&&!earlySpan)contract(p,kind(p)==='uint64_t'?val(params[i],0n,UMAX):val(params[i]),main,cold);
    if(start<out.length)inputChecks.set(params[i],[start,out.length-start]);
    env.set(p.name,scoped(params[i],p));
   });
   if(directPair)line('#endif');
   state=params;
   if(columns)requireIt(!again(fn));
   if(!again(fn))fn.params.forEach(p=>listed(p)||settled(env.get(p.name)));
   // A call of itself in the last place starts over here and needs no more room.
   if(fn.deep){line('if (stackSpent()) return false;');defs.set(fn.name,ident)}
   out.push('again: __attribute__((unused));');
   for(const s of fn.requires)line('if (!'+expr(s.e,env).id+') return false;');
   const bodyStart=out.length;
   // Whole-function identities and proven finite tables can eliminate
   // operations altogether. Width planning only lowers residual work.
   if(span){
     // For columns, leave the vector lanes free for independent rows.
     const word=columns?'uint32_t':'uint64_t';
     const lanes=!columns&&require('./arithfold.js').spanLanes(span,upper(hi,bounds(fn.params[1])[1]),params,line);
     // Each sum of a residue and its quotient is at most the input.
     for(const [i,id] of params.entries()){
       line('const '+word+' start'+i+' = uint32_t('+id+') % '+span+'u;');
       line('const '+word+' end'+i+' = start'+i+' + uint32_t('+id+') / '+span+'u;');
     }
     line('const '+word+' left = std::max(start0,start1), right = std::min(end0,end1);');
     line('const int64_t foldResult = right > left ? right - left : 0;');
     if(lanes)line('#endif');
   }
   // Move a single interval check into the general formula only when
   // the shortcut itself proves that input valid. CLI validation stays
   // in the prologue, separate from arithmetic that must never retry.
   const defer=id=>inputChecks.has(id)?out.splice(...inputChecks.get(id)):[];
   const jump=()=>require('./polyjump.js')(fn,env,line,cli,lit,helpers||functions,main?jumpInfo:null,cli?null:defer)||
     require('./cyclejump.js')(fn,env,line,lit,helpers||functions,main?jumpInfo:null);
   // A single standalone entry may omit helper definitions only if their
   // complete arithmetic has been incorporated into the symbolic jump.
   if(helpers)requireIt(jump());
   // Report the pass that actually accepted the entry. Reporting is opt-in
   // so normal certificates and the order of existing passes stay stable.
   const choose=(op,accepted)=>{
     if(accepted&&main&&jumpInfo?.trace)jumpInfo.instruction=op;
     return accepted;
   };
   const arithmetic=helpers||choose('PACK.EVAL',span)||
      (fn.rangeSum&&choose('LOOP.FOLD',require('./rangefold.js').word(fn,env,line,lit)))||
      choose('LOOP.FOLD',require('./collapse.js')(fn,env,line,cli))||
      choose('PACK.EVAL',require('./wordselect.js')(fn,env,line,lit))||choose('FUSED.ARITH',require('./instructionfold.js')(fn,env,line,lit,columns))||choose('FUSED.ARITH',require('./arithfold.js')(fn,env,line,lit,columns));
   const reduced=!arithmetic&&choose('FILTER.REDUCE',require('./reductions.js')(fn,env,line,columns));
   const specialized=arithmetic||reduced||
      (main&&choose('MATCH.MANY',require('./packedclasses.js')(fn,env,line,lit)))||
      choose('DIGIT.FOLD',require('./radix.js')(fn,env,line,lit))||
      choose('BIT.FOLD',require('./bitloops.js')(fn,env,line,lit,columns))||
      choose('RECUR.JUMP',require('./recurrence.js')(fn,env,line,lit,columns))||
      choose('RECUR.JUMP',require('./recjump.js')(fn,env,line,cli))||
      choose('LOOP.FOLD',require('./moments.js')(fn,env,line,cli))||
      choose('SCAN.REDUCE',require('./streamfold.js')(fn,env,line,cli))||
      choose('SCAN.RUNS',require('./maxruns.js')(fn,env,line,lit,cli))||
      choose('SCAN.WINDOW',require('./windows.js')(fn,env,line,cli))||
      choose('LOOP.FUSE',require('./joinloops.js')(fn,env,line,cli))||
      choose('LOOP.SIMD',require('./loopvector.js')(fn,env,line,cli,main?functions:[]))||
      choose('ADDRESS.FUSE',require('./combine.js')(fn,env,line,cli))||
      (main && choose('TABLE.LOOKUP',require('./freeze.js').residue(fn,env,line,columns)))||
      (main && !entryPlan && jump());
   // The parameter guards above run before any narrowing. Only specialize
   // the entry here. An expanded call must prove every helper contract
   // from these inputs before it can bypass the ordinary helper ABI.
   const Width=require('./width.js');
   const plan=!specialized && main && !fn.service && !fn.fields &&
     (entryPlan||Width.plan(fn)||Width.callPlan(functions));
   const [outLo,outHi]=bounds(fn);
   const packed=plan && BigInt(plan.output.lo)>=outLo && BigInt(plan.output.hi)<=outHi &&
     plan.inputs.every((p,i)=>{
      const actual=env.get(fn.params[i].name);
      return actual.lo>=BigInt(p.lo) && actual.hi<=BigInt(p.hi) && (!p.nonzero||fn.params[i].nonzero);
     });
   if(entryPlan&&!packed)throw retry;
   if(packed){
    if(main&&jumpInfo?.trace)jumpInfo.instruction=functions.length>1?'FUSED.CALL':'WIDTH.EVAL';
    line('const '+Width.ctype(plan.output.type)+' foldResult = '+Width.scalar(plan,params)+';');
   }
   if(specialized||packed){
    if(probe&&main&&!reduced)probe.complete=true;
    if(!packed)contract(fn,val('foldResult'));
    line('*out = foldResult; return true;');
   }else{
    if(probe)throw retry;
    const lowered=RC.lower(fn,129);
    writes.clear();
    collectWrites(lowered);
    const slots=require('./slots.js').plan(fn,lowered,cell,saved);
    storage=Storage.plan(fn,lowered,cell,saved,slots);
    block(lowered,env,fn,slots);
   }
   // Standalone mode has no GMP retry target. Reject a possible exit,
   // including one introduced by a local range check or a new lowering.
   if(cli)requireIt(!roomy&&!out.slice(bodyStart).some(x=>x.includes('false')));
   line('return false;');close();
   defs.set(fn.name,ident);
  }
  if(roomy)out.splice(0,0,...rooms.split('\n'),'');
  return out.join('\n')+'\n';
 }catch(e){
  if(e===retry)return '';
  throw e;
 }
}
// Literal preconditions and annotated input ranges have identical bounds.
// Adapt a copy only for code generation. The checker's internal low/high
// estimates never grant a narrower external input contract.
fast.withContracts=functions=>{
 if(!functions||functions.length!==1)return functions;
 const f=functions[0];
 if(f.service||f.maybe||f.when||f.requires.length||f.externalIO||f.deep||
    f.resources||f.fields||f.unit||f.type!=='int')return functions;
 let changed=false;
 const params=f.params.map(p=>{
   if(p.domain||p.type!=='int'||p.declaration!=='int'||p.nonzero||p.changed||
      p.flow||p.num||p.wraps||p.low!=null||p.high!=null||
      typeof p.floor!=='bigint'||typeof p.ceiling!=='bigint'||
      p.floor<0n||p.floor>p.ceiling||p.ceiling>MAX)return p;
   const {floor,ceiling,...rest}=p;
   changed=true;
   return {...rest,declaration:'int['+floor+'..'+ceiling+']',domain:[floor,ceiling]};
 });
 if(!changed)return functions;
 return Object.assign(functions.slice(),functions,{0:{...f,params}});
};

// The batch entry owns the only call site of this private specialization.
// Hoist every input check, including the otherwise unused second column.
// Standalone lowering must establish that the loop body cannot retry.
fast.columns=(functions,symbol)=>{
 const f=functions[0];
 if(functions.length!==1||!/^raptor_[a-zA-Z0-9_]{1,48}$/.test(symbol)||
    f.service||f.deep||f.fields||f.maybe||f.unit||f.resources||f.externalIO||
    f.requires.length||f.type!=='int'||kind(f)!=='int64_t'||f.params.length!==2)return null;
 const intervals=[];
 for(const p of f.params){
   if(p.type!=='int'||!p.domain||p.nonzero||p.flow||p.wraps||p.num)return null;
   const [lo,hi]=bounds(p);
   if(lo!==p.domain[0]||hi!==p.domain[1]||lo<0n||lo>hi||hi>4294967295n)return null;
   intervals.push([Number(lo),Number(hi)]);
 }
 const body=lowerWord(functions,'raptor_lane',true,null,null,null,null,true);
 if(!body)return null;
 return {body,intervals};
};
fast.jumpCli=(functions,name,info)=>lowerWord([functions.at(-1)],name,true,null,null,info,functions);
fast.cell=cell;
fast.listed=listed;
fast.lit=lit;
fast.unsigned=p=>kind(p)==='uint64_t';
module.exports=fast;
