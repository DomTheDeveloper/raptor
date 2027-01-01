'use strict';
// Refine the state of a counted, straight-line recurrence. A terminating
// test on a sum of squares proves a box invariant at the next loop head.
// Establish it on the first trip with guards, never by trusting the seed.
// Facts about assignments are local to the body and die on every exit.
const max=(1n<<63n)-1n;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&!x.act;
const op=(e,o)=>plain(e)&&e.k==='binary'&&e.op===o;
const name=(e,n)=>plain(e)&&e.k==='name'&&e.name===n;
const num=(e,v)=>plain(e)&&e.k==='num'&&e.v===v;
function root(n){
  let lo=0n,hi=1n<<32n;
  while(hi-lo>1n){const m=(lo+hi)>>1n;if(m*m>n)hi=m;else lo=m}
  return lo;
}
module.exports=function normLoop(s,env,line){
  if(!plain(s)||!s.counter||s.body.length<3)return null;
  const k=s.counter.name,end=s.e.b,step=s.body.at(-1),test=s.body.at(-2);
  if(!op(s.e,'<')||!name(s.e.a,k)||!plain(end)||end.k!=='name'||end.name===k||
    !plain(step)||step.k!=='set'||step.name!==k||!op(step.e,'+')||
    !name(step.e.a,k)||!num(step.e.b,1n)||!plain(test)||test.k!=='if'||
    test.yes.length!==1||test.yes[0].k!=='return'||test.no.length||!op(test.e,'>'))return null;
  const limit=env.get(end.name),idx=env.get(k);
  if(!limit||limit.size||limit.hi>max||limit.hi<=-(1n<<63n)||!idx||idx.size||idx.hi>max)return null;
  let a=test.e.a,b=test.e.b;
  if(op(a,'-')&&num(b,0n)){b=a.b;a=a.a}
  if(!plain(b)||b.k!=='num'||b.v<0n||b.v>max)return null;
  const state=new Set(),params=new Set(),locals=new Set();
  const norm=e=>{
    if(op(e,'+'))return norm(e.a)&&norm(e.b);
    if(!op(e,'*')||!name(e.a,e.b.name)||!name(e.b,e.a.name))return false;
    state.add(e.a.name);return true;
  };
  if(!norm(a)||state.has(k)||state.has(end.name))return null;
  const arg=e=>{
    if(!plain(e))return false;
    if(e.k==='num')return true;
    if(e.k==='binary')return ['+','-','*','/'].includes(e.op)&&arg(e.a)&&arg(e.b);
    if(e.k!=='name')return false;
    if(!state.has(e.name)&&!locals.has(e.name)&&e.name!==k&&e.name!==end.name)params.add(e.name);
    return true;
  };
  for(const x of s.body.slice(0,-2)){
    if(!plain(x)||!arg(x.e))return null;
    if(x.k==='let'&&!env.has(x.name)&&!locals.has(x.name))locals.add(x.name);
    else if(x.k!=='set'||!state.has(x.name))return null;
  }
  const scope=new Map(env),guards=[];
  function refine(n,r){
    const v=env.get(n);
    if(!v||v.size||v.hi>max||v.lo>r||v.hi< -r)return false;
    if(v.lo< -r||v.hi>r)guards.push('uint64_t('+v.id+') + '+r+'ULL > '+(r*2n)+'ULL');
    scope.set(n,{...v,lo:v.lo> -r?v.lo:-r,hi:v.hi<r?v.hi:r});return true;
  }
  const radius=root(b.v);
  for(const n of state)if(!refine(n,radius))return null;
  // A fast subdomain for invariant offsets. Outliers still have the
  // original exact implementation. No arithmetic is assumed to fit.
  for(const n of params)if(!refine(n,1n<<30n))return null;
  line('// invariant from norm guard');
  if(guards.length)line('if ('+guards.join(' || ')+') return false;');
  // The loop test proves k < end. Only the final increment can write k.
  scope.set(k,{...idx,hi:limit.hi-1n});
  return scope;
};
