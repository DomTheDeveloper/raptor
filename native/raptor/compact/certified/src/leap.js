'use strict';
/* Loops whose trips can be taken together.

   If a trip only adds, subtracts and multiplies by numbers that depend on the counter alone,
   then it is a matrix, and many trips are the product of their matrices:
     while i < n: a, b = b, a + b      one matrix, squared again and again (log n products)
     while i > 0: r = r * i            another matrix each time, multiplied as a tree
   The number of trips follows from the counter and the bound (Fast.lean).

   leap(s) describes such a loop, or returns null:
     counter, step, op, bound   the test is "counter op bound", and a trip adds step
     state                      the names whose values form the vector, in order
     rows                       rows[i][j] is what variable j adds to variable i, as a
                                polynomial in the counter: [c0, c1, ...]
     same                       is every trip the same matrix? */
const most=4,degree=3;
const trim=p=>{const q=[...p];while(q.length&&q.at(-1)===0n)q.pop();return q};
const plus=(p,q,s=1n)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0n)+s*(q[i]||0n)));
const times=(p,q)=>{const r=Array(Math.max(0,p.length+q.length-1)).fill(0n);p.forEach((a,i)=>q.forEach((b,j)=>r[i+j]+=a*b));return trim(r)};
const flip={'<':'>','<=':'>=','>':'<','>=':'<='};
function leap(s){
 if(s.k!=='while'||s.e.k!=='binary'||!(s.e.op in flip))return null;
 const moved=new Set(),locals=new Set();
 for(const x of s.body){
  if(x.parallel||x.flow||x.wraps||x.num||x.type&&x.type!=='int'||x.bool)return null;
  if(x.k==='let'||x.k==='var')locals.add(x.name);else if(x.k==='set'){if(!locals.has(x.name))moved.add(x.name)}else return null;
 }
 const plain=e=>e.k==='num'||e.k==='name'&&!moved.has(e.name)&&!locals.has(e.name);
 let {op,a,b}=s.e;
 if(plain(a)){[a,b]=[b,a];op=flip[op]}
 if(a.k!=='name'||!moved.has(a.name)||!plain(b))return null;
 const counter=a.name,now=new Map(),used=new Set();
 // A value is a sum of variables with polynomials in the counter: Map(name -> polynomial). '' is the number 1.
 const value=e=>{
  if(e.wraps||e.flow)return null;
  if(e.k==='num')return new Map(e.v?[['',[e.v]]]:[]);
  if(e.k==='name'){if(now.has(e.name))return now.get(e.name);if(e.name===counter)return new Map([['',[0n,1n]]]);used.add(e.name);return new Map([[e.name,[1n]]])}
  if(e.k!=='binary'||!['+','-','*'].includes(e.op))return null;
  const x=value(e.a),y=value(e.b);if(!x||!y)return null;
  const r=new Map();
  if(e.op==='*'){
   const only=v=>!v.size||v.size===1&&v.has('');
   const [k,v]=only(x)?[x.get('')||[],y]:only(y)?[y.get('')||[],x]:[null];if(!k)return null;
   for(const [n,p] of v){const q=times(p,k);if(q.length>degree+1)return null;if(q.length)r.set(n,q)}
   return r;
  }
  for(const n of new Set([...x.keys(),...y.keys()])){const p=plus(x.get(n)||[],y.get(n)||[],e.op==='-'?-1n:1n);if(p.length)r.set(n,p)}
  return r;
 };
 for(const x of s.body){const v=value(x.e);if(!v)return null;now.set(x.name,v)}
 const next=now.get(counter),step=next.size===1&&next.get('')?.length===2&&next.get('')[1]===1n?next.get('')[0]:0n;
 if(!step||(step>0n)!==(op[0]==='<'))return null;
 // What a later trip reads has to be in the vector. A name that no trip changes keeps its value.
 moved.delete(counter);
 const state=[...moved],rows=[];if(!state.length)return null;
 for(let i=0;i<state.length;i++){
  const v=moved.has(state[i])?now.get(state[i]):new Map([[state[i],[1n]]]);
  for(const n of v.keys())if(n&&!state.includes(n)){if(locals.has(n))return null;state.push(n)}
  rows.push(v);
 }
 // Without the counter in front of a variable, every trip is the same matrix over 1, i, i*i ...
 const same=rows.every(v=>[...v].every(([n,p])=>!n||p.length<=1));
 const ones=Math.max(0,...rows.map(v=>v.get('')?.length||0));
 if(same){
  for(let d=0;d<ones;d++)state.push('^'+d);
  if(state.length>most+1)return null;
  const at=n=>state.indexOf(n),full=rows.map(v=>{const r=state.map(()=>0n);for(const [n,p] of v)if(n)r[at(n)]=p[0];else p.forEach((c,d)=>r[at('^'+d)]=c);return r});
  // (i + step)^d in the powers of i
  let power=[1n];for(let d=0;d<ones;d++){const r=state.map(()=>0n);power.forEach((c,j)=>r[at('^'+j)]=c);full.push(r);power=times(power,[step,1n])}
  // Do the numbers grow at all? A sum of small numbers is quicker one at a time if it is short.
  return {counter,step,op,bound:b,state,rows:full.map(r=>r.map(c=>c?[c]:[])),same,moved:[...moved]};
 }
 if(ones)state.push('^0');
 if(state.length>most)return null;
 const full=rows.map(v=>state.map(n=>v.get(n==='^0'?'':n)||[]));
 if(ones)full.push(state.map(n=>n==='^0'?[1n]:[]));
 if(full.some(r=>r.some(p=>p.some(c=>c>1000000n||c<-1000000n))))return null;
 return {counter,step,op,bound:b,state,rows:full,same,moved:[...moved]};
}
/* The helpers in C++. Every matrix has K rows and K columns, row by row. */
const runtime=`
// How many trips has a loop left? 0 if few, or if they do not fit a word.
static uint64_t tripsLeft(const Z &from, const Z &to, long step, bool also) {
    Z gap = step > 0 ? Z(to - from) : Z(from - to);
    if (also) gap += 1;
    if (sgn(gap) <= 0) return 0;
    const unsigned long by = step > 0 ? static_cast<unsigned long>(step) : 0UL - static_cast<unsigned long>(step);
    mpz_cdiv_q_ui(gap.get_mpz_t(), gap.get_mpz_t(), by);
    return gap.fits_ulong_p() ? gap.get_ui() : 0;
}
template<size_t K> static void product(Z (&out)[K*K], const Z (&a)[K*K], const Z (&b)[K*K]) {
    for (size_t i = 0; i < K; ++i) for (size_t j = 0; j < K; ++j) {
        Z &sum = out[i*K+j];sum = 0;
        for (size_t k = 0; k < K; ++k) if (sgn(a[i*K+k]) && sgn(b[k*K+j])) mpz_addmul(sum.get_mpz_t(), a[i*K+k].get_mpz_t(), b[k*K+j].get_mpz_t());
    }
}
template<size_t K> static void apply(const Z (&a)[K*K], Z (&x)[K]) {
    Z y[K];
    for (size_t i = 0; i < K; ++i) for (size_t k = 0; k < K; ++k) if (sgn(a[i*K+k])) mpz_addmul(y[i].get_mpz_t(), a[i*K+k].get_mpz_t(), x[k].get_mpz_t());
    for (size_t i = 0; i < K; ++i) mpz_swap(x[i].get_mpz_t(), y[i].get_mpz_t());
}
// The same matrix for every trip.
template<size_t K> static void leapSame(Z (&a)[K*K], Z (&x)[K], uint64_t trips) {
    Z next[K*K];
    for (;;) {
        if (trips & 1) apply<K>(a, x);
        if (!(trips >>= 1)) return;
        product<K>(next, a, a);
        for (size_t i = 0; i < K*K; ++i) mpz_swap(a[i].get_mpz_t(), next[i].get_mpz_t());
    }
}
// Another matrix for each trip. Words hold as many trips as they can, then a tree of long products follows.
template<size_t K, class F> static bool leapTree(const F &trip, Z (&x)[K], int64_t from, int64_t step, uint64_t trips) {
    struct Part { Z m[K*K]; size_t size; };
    std::vector<std::unique_ptr<Part>> parts;
    const auto merge = [&] {
        std::unique_ptr<Part> last = std::move(parts.back());parts.pop_back();
        std::unique_ptr<Part> both(new Part);both->size = parts.back()->size + last->size;
        product<K>(both->m, last->m, parts.back()->m);
        parts.back() = std::move(both);
    };
    int64_t now[K*K], one[K*K], next[K*K];bool some = false;
    const auto push = [&] {
        std::unique_ptr<Part> part(new Part);part->size = 1;
        for (size_t i = 0; i < K*K; ++i) part->m[i] = static_cast<long>(now[i]);
        parts.push_back(std::move(part));
        while (parts.size() > 1 && parts[parts.size()-2]->size <= parts.back()->size) merge();
    };
    for (uint64_t t = 0; t < trips; ++t, from += step) {
        if (!trip(from, one)) return false;
        bool fits = some;
        for (size_t i = 0; fits && i < K; ++i) for (size_t j = 0; fits && j < K; ++j) {
            int64_t sum = 0;
            for (size_t k = 0; k < K; ++k) {
                int64_t p;
                if (__builtin_mul_overflow(one[i*K+k], now[k*K+j], &p) || __builtin_add_overflow(sum, p, &sum)) fits = false;
            }
            next[i*K+j] = sum;
        }
        if (some && !fits) push();
        std::memcpy(now, fits ? next : one, sizeof now);some = true;
    }
    if (some) push();
    while (parts.size() > 1) merge();
    if (!parts.empty()) apply<K>(parts[0]->m, x);
    return true;
}`;
module.exports={leap,runtime};
