'use strict';
// Stable argmin over an array with a separate eligibility mask. Only
// unrestricted local integers may hold the value, position and counter.
// No calls, writes to arrays, arithmetic policies or observable steps.
const max=(1n<<63n)-1n;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&
  !x.act&&!x.nonzero&&!x.auto&&!x.path;
const ref=(x,k)=>plain(x)&&x.k==='name'&&x.name===k;
const binary=(x,op)=>plain(x)&&x.k==='binary'&&x.op===op;
const literal=x=>plain(x)&&x.k==='num'&&x.v>=0n&&x.v<=max;
const unrestricted=x=>plain(x)&&x.k==='var'&&x.type==='int'&&
  x.declaration==='int'&&!x.domain&&x.floor==null&&x.ceiling==null&&
  x.high==null&&x.low==null;

module.exports=function maskedMin(s,env,fresh,line,fn){
  if(fn.service||fn.gives||!plain(s)||s.k!=='while'||!s.counter||
     !binary(s.e,'<')||s.body.length!==2)return false;
  const k=s.counter.name,[branch,step]=s.body;
  if(!ref(s.e.a,k)||!plain(step)||step.k!=='set'||step.name!==k||
     !binary(step.e,'+')||!ref(step.e.a,k)||!literal(step.e.b)||step.e.b.v!==1n)return false;
  if(!plain(branch)||branch.k!=='if'||branch.no.length||branch.yes.length!==2||
     !plain(branch.e)||branch.e.k!=='logic'||branch.e.op!=='and')return false;
  const {a:eligible,b:better}=branch.e;
  if(!(binary(eligible,'==')||binary(eligible,'!='))||!literal(eligible.b)||
     !binary(better,'<')||!plain(better.b)||better.b.k!=='name')return false;
  const read=x=>plain(x)&&x.k==='index'&&!x.more&&ref(x.index,k);
  if(!read(eligible.a)||!read(better.a))return false;
  const mask=env.get(eligible.a.name),values=env.get(better.a.name);
  if([mask,values].some(a=>!a?.size||a.hi>max||a.owner||a.room||a.packed))return false;
  if(!branch.yes.every(x=>plain(x)&&x.k==='set'))return false;
  const setIndex=branch.yes.find(x=>ref(x.e,k));
  const setValue=branch.yes.find(x=>read(x.e)&&x.e.name===better.a.name);
  if(!setIndex||!setValue||setValue.name!==better.b.name)return false;
  const keys=[k,setIndex.name,setValue.name];
  if(new Set(keys).size!==3||keys.some(name=>!unrestricted(env.get(name)?.decl)))return false;
  const [i,at,best]=keys.map(name=>env.get(name).id);
  const end=s.e.b;
  let n;
  if(literal(end))n='INT64_C('+end.v+')';
  else{
    if(!plain(end)||end.k!=='name'||keys.includes(end.name))return false;
    const limit=env.get(end.name);
    if(!limit||limit.size||limit.hi>max)return false;
    n=limit.id;
  }
  const allowed=j=>mask.id+'['+j+'] '+eligible.op+' INT64_C('+eligible.b.v+')';
  // The original loop performs no reads on an empty range. Otherwise
  // checking both extents up front is conservative for masked-out values.
  line('if ('+i+' < '+n+') { // stable masked minimum');
  line('    if ('+i+' < 0 || '+n+' > '+mask.size.id+' || '+n+' > '+values.size.id+') return false;');
  line('    constexpr int lanes = 32;');
  line('    if ('+n+' - '+i+' >= lanes) {');
  line('        int64_t low[lanes], pos[lanes];');
  line('        for (int l=0; l<lanes; ++l) { low[l]='+best+'; pos[l]='+n+'; }');
  // Each lane visits increasing indices; strict comparison retains its
  // first winner. The conditional read preserves mask short-circuiting.
  line('        for (; '+n+' - '+i+' >= lanes; '+i+' += lanes) {');
  line('#if defined(__GNUC__) && !defined(__clang__)');
  line('#pragma GCC ivdep');
  line('#endif');
  line('            for (int l=0; l<lanes; ++l) {');
  line('                const int64_t j = '+i+' + l;');
  line('                const int64_t v = '+allowed('j')+' ? '+values.id+'[j] : '+best+';');
  line('                const bool take = v < low[l];');
  line('                low[l] = take ? v : low[l];');
  line('                pos[l] = take ? j : pos[l];');
  line('            }');
  line('        }');
  // Merge by (value, position). A lane with no strict improvement has
  // position n and cannot replace the initial pair, even on a tie.
  line('        int64_t winner = '+n+';');
  line('        for (int l=0; l<lanes; ++l) {');
  line('            if (low[l] < '+best+' || (low[l] == '+best+' && pos[l] < winner)) {');
  line('                '+best+' = low[l]; winner = pos[l];');
  line('            }');
  line('        }');
  line('        if (winner < '+n+') '+at+' = winner;');
  line('    }');
  line('    for (; '+i+' < '+n+'; ++'+i+') {');
  line('        if ('+allowed(i)+' && '+values.id+'['+i+'] < '+best+') {');
  line('            '+best+' = '+values.id+'['+i+']; '+at+' = '+i+';');
  line('        }');
  line('    }');
  line('}');
  return true;
};
