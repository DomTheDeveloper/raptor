'use strict';
// A complete binary heap with n internal nodes has its leaves at [n,2n].
// For affine leaves and an affine modular parent, the root is affine in
// the round number, modulo m. Only the sum of those roots may escape.
const miss=Symbol('not an affine tree');
const need=ok=>{if(!ok)throw miss};
function node(v,k,keys){
  need(v&&v.k===k);
  const fields=keys.split(' ');
  for(const key of Object.keys(v))
    need(key==='k'||key==='line'||fields.includes(key)||v[key]===undefined);
}
function lit(e){
  node(e,'num','v');
  need(typeof e.v==='bigint'&&e.v>=0n);
  return e.v;
}
function ref(e,x){node(e,'name','name');need(e.name===x)}
function op(e,code){node(e,'binary','op a b');need(e.op===code)}
function variable(v){
  node(v,'var','name e type declaration inferred counts');
  need(v.type==='int'&&v.declaration==='int');
}
function step(s,x,code){
  node(s,'set','name e');need(s.name===x);
  op(s.e,code);ref(s.e.a,x);need(lit(s.e.b)===1n);
}
function counter(v,s){
  variable(v);need(lit(v.e)===0n);
  node(s,'while','counter e body');op(s.e,'<');ref(s.e.a,v.name);
  step(s.body.at(-1),v.name,'+');
}
function index(e,array){
  node(e,'index','name index site');need(e.name===array);
  return e.index;
}
function put(s,array,check){
  node(s,'put','name index e at');need(s.name===array);
  check(s.index);
  if(s.at)check(index(s.at,array));
}
// Only sums, nonnegative constants and literal multipliers. Since there
// are no negative intermediates, source % agrees with modular arithmetic.
function affine(e,atom,m){
  if(e.k==='num')return [0n,0n,lit(e)%m];
  if(e.k!=='binary')return atom(e);
  if(e.op==='+'){
    op(e,'+');
    const a=affine(e.a,atom,m),b=affine(e.b,atom,m);
    return a.map((x,i)=>(x+b[i])%m);
  }
  op(e,'*');
  const [x,y]=e.a.k==='num'?[e.a,e.b]:[e.b,e.a],scale=lit(x)%m;
  return affine(y,atom,m).map(v=>v*scale%m);
}
function recognize(s,env,fn){
  // Match the whole use of the array. No aliases, extra reads, contracts
  // on intermediate values, side effects or other live loop outputs.
  need(fn.mode==='finite'&&fn.type==='int'&&!fn.service&&!fn.gives&&!fn.fields&&
       !fn.wraps&&!fn.flow&&!fn.num&&!fn.externalIO&&!fn.assertions.length&&
       fn.params.length===2&&fn.params.every(p=>p.type==='int'&&!p.changed)&&
       fn.body.length===5&&fn.body[3]===s);
  const [array,total,round,,result]=fn.body;
  node(array,'array','name type declaration exact e');
  need(Number.isSafeInteger(array.exact)&&array.exact>=3&&array.exact<=2147483647&&
       array.type==='int['+array.exact+']'&&array.declaration==='int[='+array.exact+']'&&
       lit(array.e)===0n&&env.get(array.name)?.own);
  variable(total);need(lit(total.e)<=2147483647n);
  node(result,'return','e');ref(result.e,total.name);
  counter(round,s);need(s.body.length===6);
  const [leaf,fill,parent,fold,sum]=s.body;
  counter(leaf,fill);need(fill.body.length===2);
  variable(parent);
  const n=parent.e.name,rounds=s.e.b.name;
  ref(parent.e,n);ref(s.e.b,rounds);
  need(new Set([n,rounds,leaf.name,parent.name,round.name,total.name,array.name]).size===7);
  need(fn.params.every(p=>p.name===n||p.name===rounds));
  op(fill.e.b,'+');ref(fill.e.b.a,n);need(lit(fill.e.b.b)===1n);
  put(fill.body[0],array.name,i=>{
    op(i,'+');ref(i.a,n);ref(i.b,leaf.name);
  });
  node(fold,'while','e body');need(fold.body.length===2);
  op(fold.e,'>');ref(fold.e.a,parent.name);need(lit(fold.e.b)===0n);
  step(fold.body[0],parent.name,'-');
  put(fold.body[1],array.name,i=>ref(i,parent.name));
  node(sum,'set','name e');need(sum.name===total.name);
  op(sum.e,'+');ref(sum.e.a,total.name);need(lit(index(sum.e.b,array.name))===0n);
  const expr=fold.body[1].e;
  op(expr,'%');
  const m=lit(expr.b);need(m>0n&&m<=2147483647n);
  const [a,b,c]=affine(fill.body[0].e,e=>{
    if(e.name===leaf.name){ref(e,leaf.name);return [1n,0n,0n]}
    ref(e,round.name);return [0n,1n,0n];
  },m);
  const [p,q,k]=affine(expr.a,e=>{
    const i=index(e,array.name);
    op(i,'+');op(i.a,'*');
    const [two,x]=i.a.a.k==='num'?[i.a.a,i.a.b]:[i.a.b,i.a.a];
    need(lit(two)===2n);ref(x,parent.name);
    const child=lit(i.b);need(child===1n||child===2n);
    return child===1n?[1n,0n,0n]:[0n,1n,0n];
  },m);
  return {n:env.get(n).id,rounds:env.get(rounds).id,total:env.get(total.name).id,
          max:Math.floor((array.exact-1)/2),a,b,c,p,q,k,m};
}

module.exports=function affineTree(s,env,fresh,line,fn){
  let plan;
  try{plan=recognize(s,env,fn)}catch(e){if(e===miss)return false;throw e}
  const {n,rounds,total,max,a,b,c,p,q,k,m}=plan;
  // At width w=2^floor(log2(n+1)), the first h=n+1-w nodes have two
  // leaf children, the rest are leaves. Each path weighs the product of
  // its left/right coefficients. Compute the total weight and weighted
  // sum of indices for [0,w) and [0,h), extending h one low bit at a time.
  // The next right half shifts each index by w. At most three products
  // of residues are added before reduction, so the largest such sum is
  // below 3*2^62. The mul helper receives two operands below 2^32.
  // The exact sum of roots plus its
  // initializer is bounded by (2^31-1)^2 + (2^31-1), within int64_t.
  const code=`{ // checked affine tree
    if (${n} < 1 || ${n} > ${max} || uint64_t(${rounds}) > 2147483647u) return false;
    constexpr uint64_t M=${m}, P=${p}, Q=${q}, K=${k}, S=(P+Q)%M;
    constexpr uint64_t A=${a}, B=${b}, C=${c};
    auto mul=[](uint64_t x,uint64_t y){ return x*y % M; };
    const uint64_t leaves=uint64_t(${n})+1;
    uint64_t w=1, mass=1%M, moment=0, prefix=0, first=0, bias=0;
    for (; 2*w<=leaves; w*=2) {
        if (leaves & w) {
            first=(P*moment + Q*(first+mul(w,prefix)))%M;
            prefix=(P*mass + Q*prefix)%M;
        } else {
            first=mul(P,first);
            prefix=mul(P,prefix);
        }
        moment=(S*moment + Q*mul(w,mass))%M;
        mass=mul(S,mass);
        bias=(S*bias+K)%M;
    }
    // For t<h children start at leaf w-h+2t. Otherwise t is leaf t-h.
    const uint64_t h=leaves-w, suffix=(mass+M-prefix)%M;
    const uint64_t tail=(moment+2*M-first-mul(h,suffix))%M;
    const uint64_t base=(mul(S,mul(A,w-h)+C) + Q*A + K)%M;
    uint64_t root=(bias+mul(base,prefix)+mul(2*mul(S,A),first)+mul(A,tail)+mul(C,suffix))%M;
    const uint64_t delta=mul(B,mul(S,prefix)+suffix);
    for (uint64_t r=0; r<uint64_t(${rounds}); ++r) {
        ${total} += int64_t(root);
        root += delta;
        if (root>=M) root-=M;
    }
}`;
  for(const row of code.split('\n'))line(row);
  return true;
};
