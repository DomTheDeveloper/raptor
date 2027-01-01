'use strict';
// Skip exact repetitions of the whole live state. A write-only reduction
// can advance by the observed sum over each cycle. See CycleJump.lean.
const MAX=(1n<<63n)-1n,MIN=-MAX-1n;
const no=Symbol('keep source loop');
function need(ok){if(!ok)throw no}
const min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.check&&!x.act&&!x.path&&
  !x.fit&&!x.rc&&!x.view&&!x.hands&&!x.nonzero&&!x.changed&&!x.out&&
  x.low==null&&x.high==null&&x.floor==null&&x.ceiling==null;
const scalar=x=>plain(x)&&x.type==='int'&&!x.domain&&(!x.declaration||x.declaration==='int');
const pure=f=>scalar(f)&&f.mode==='finite'&&!f.unit&&!f.maybe&&!f.deep&&!f.fields&&
  !f.externalIO&&!f.service&&!f.resources&&!f.risky&&!f.probe&&!f.gives&&!f.when&&
  !f.requires?.length&&!f.assertions?.length&&!f.failures?.length&&!f.pacts?.length&&
  !f.handled?.length&&!f.demands?.length;
const ref=(x,k)=>plain(x)&&x.k==='name'&&x.name===k;
const literal=(x,c)=>plain(x)&&x.k==='num'&&x.v===c;
function plan(fn,env,lit,functions){
  const loop=fn.body.at(-2),ret=fn.body.at(-1),test=loop.e;
  need(pure(fn)&&fn.params.length<=12&&fn.body.length<=16&&plain(loop)&&
    loop.body.length<=32&&plain(test)&&test.k==='binary'&&plain(test.a)&&
    test.a.k==='name'&&['<','<=','>'].includes(test.op)&&plain(ret));
  const up=test.op!=='>',clock=test.a.name;
  const helpers=new Map(functions.slice(0,-1).map(f=>[f.name,f])),called=new Set();
  const prefix=[],body=[],suffix=[];
  let lines=prefix,serial=0;
  function value(id,lo,hi){
    need(lo>=MIN&&lo<=hi&&hi<=MAX);
    return {id,lo,hi};
  }
  function local(code,lo,hi){
    const id='cjV'+serial++;
    lines.push('const int64_t '+id+' = '+code+';');
    return value(id,lo,hi);
  }
  const args=new Map();
  for(const p of fn.params){
    const v=env.get(p.name);
    need(plain(p)&&p.type==='int'&&v&&!v.size);
    args.set(p.name,value(v.id,v.lo,v.hi));
  }
  let nodes=0;
  function read(e,b,depth=0){
    need(++nodes<=512&&plain(e));
    if(e.k==='name'){need(b.has(e.name));return b.get(e.name)}
    if(e.k==='num')return value(lit(e.v),e.v,e.v);
    if(e.k==='call'){
      const f=helpers.get(e.name);
      need(depth<4&&f&&pure(f)&&!e.need&&!e.fits?.some(Boolean)&&f.params.every(scalar)&&
        f.params.length===e.args.length&&f.body.length===1&&plain(f.body[0])&&f.body[0].k==='return');
      called.add(f.name);
      const map=new Map(f.params.map((p,i)=>[p.name,read(e.args[i],b,depth+1)]));
      return read(f.body[0].e,map,depth+1);
    }
    need(e.k==='binary');
    const x=read(e.a,b,depth),y=read(e.b,b,depth);
    const make=(lo,hi)=>local(x.id+' '+e.op+' '+y.id,lo,hi);
    switch(e.op){
      case '+':return make(x.lo+y.lo,x.hi+y.hi);
      case '-':return make(x.lo-y.hi,x.hi-y.lo);
      case '*':case '/':{
        const mul=e.op==='*';
        need(mul||y.lo>0n);
        const op=(a,c)=>mul?a*c:a/c;
        const z=[op(x.lo,y.lo),op(x.lo,y.hi),op(x.hi,y.lo),op(x.hi,y.hi)];
        return make(z.reduce(min),z.reduce(max));
      }
      case '%':
        need(y.lo>0n);
        return make(x.lo<0n?1n-y.hi:0n,x.hi>0n?y.hi-1n:0n);
      case '==':case '!=':case '<':case '<=':case '>':case '>=':return make(0n,1n);
      default:throw no;
    }
  }
  const initial=new Map(args),decl=new Map(),seeds=new Map();
  function within(s,v){need(!s.domain||v.lo>=s.domain[0]&&v.hi<=s.domain[1])}
  const setup=fn.body.slice(0,-2);
  // A recursive definition with several calls may lower to saved states,
  // preceded by a base-case return. Its predicate and value must be total.
  const baseCase=setup[0]?.k==='if'?setup.shift():null;
  if(baseCase){
    need(plain(baseCase)&&baseCase.yes.length===1&&!baseCase.no.length&&
      plain(baseCase.yes[0])&&baseCase.yes[0].k==='return');
    const cond=read(baseCase.e,args),answer=read(baseCase.yes[0].e,args);
    lines.push('if ('+cond.id+') { *out = '+answer.id+'; return true; }');
  }
  for(const s of setup){
    need(plain(s)&&['let','var'].includes(s.k)&&!initial.has(s.name)&&
      (scalar(s)||loop.lowered&&s.type==='int'&&s.domain&&ref(s.e,s.original)&&args.has(s.original)));
    const v=read(s.e,initial);
    within(s,v);
    initial.set(s.name,v);seeds.set(s.name,v);decl.set(s.name,s);
  }
  need(decl.get(clock)?.k==='var');
  const start=seeds.get(clock);
  let count=start;
  if(up){
    const stop=read(test.b,args),extra=test.op==='<='?1n:0n;
    need(start.lo>=0n&&stop.lo>=0n&&stop.hi+extra<=MAX);
    const end=extra?local(stop.id+' + 1',stop.lo+1n,stop.hi+1n):stop;
    count=start.hi===0n?end:local(end.id+' > '+start.id+' ? '+end.id+' - '+start.id+' : 0',
      0n,max(0n,end.hi-start.lo));
    within(decl.get(clock),value('',start.lo,max(end.hi,start.hi)));
  }else{
    need(literal(test.b,0n));
    within(decl.get(clock),value('',0n,count.hi));
  }
  need(count.lo>=0n&&count.hi>=64n);
  // Delete exactly one monotone counter. No state or return expression
  // may depend on it. Keep the order of simultaneous recursive arguments.
  const steps=loop.body.slice();
  const tick=steps.findIndex(s=>plain(s)&&s.k==='set'&&s.name===clock);
  need(tick>=0);
  let e=steps.splice(tick,1)[0].e;
  if(loop.lowered&&plain(e)&&e.k==='name'){
    const k=steps.findIndex(s=>s.k==='let'&&s.name===e.name);
    need(k>=0&&k<tick&&scalar(steps[k])&&!initial.has(e.name));
    e=steps.splice(k,1)[0].e;
  }
  need(plain(e)&&e.k==='binary'&&e.op===(up?'+':'-')&&ref(e.a,clock)&&literal(e.b,1n));
  // Exclude the sum from the transition environment. Any dependence on
  // a prefix sum, even in a condition, rejects the plan.
  // Factor a single positive occurrence of the sum through a tree of
  // additions and subtractions. Use a zero placeholder to evaluate just
  // the increment. Other references are rejected by the environment.
  function increment(e,name,sign=1,depth=0){
    need(depth<=32);
    if(sign===1&&ref(e,name))return {k:'num',v:0n};
    if(!plain(e)||e.k!=='binary'||!['+','-'].includes(e.op))return null;
    const a=increment(e.a,name,sign,depth+1);
    if(a)return {...e,a};
    const b=increment(e.b,name,e.op==='+'?sign:-sign,depth+1);
    return b?{...e,b}:null;
  }
  let add,delta;
  for(const s of steps){
    if(!plain(s)||s.k!=='set'||s.name===clock||!scalar(decl.get(s.name)))continue;
    const d=increment(s.e,s.name);
    if(d&&(!add||ref(ret.e,s.name))){add=s;delta=d}
  }
  const states=[...seeds.keys()].filter(k=>k!==clock&&k!==add?.name);
  need(states.length>=1&&states.length<=8);
  const ids=states.map((_,i)=>'cjState'+i);
  let ranges=states.map(k=>seeds.get(k)),post,inc,converged=false;
  // Close intervals under the transition to justify all speculative
  // arithmetic, including both arms of each conditional.
  for(let pass=0;pass<10;pass++){
    lines=body;body.length=0;nodes=0;inc=null;
    const base=new Map(args);
    states.forEach((k,i)=>base.set(k,value(ids[i],ranges[i].lo,ranges[i].hi)));
    function block(xs,b,depth){
      need(depth<=8);
      for(const s of xs){
        need(++nodes<=512&&plain(s));
        if(s===add){inc=read(delta,b);continue}
        if(s.k==='if'){
          const pred=read(s.e,b);
          const yes=block(s.yes,new Map(b),depth+1),other=block(s.no,new Map(b),depth+1);
          for(const [name] of b){
            const a=yes.get(name),c=other.get(name);
            if(a!==c)b.set(name,local(pred.id+' ? '+a.id+' : '+c.id,min(a.lo,c.lo),max(a.hi,c.hi)));
          }
        }else if(s.k==='set'){
          need(b.has(s.name)&&decl.get(s.name)?.k==='var'&&s.name!==clock&&s.name!==add?.name);
          const a=read(s.e,b);
          within(decl.get(s.name),a);
          b.set(s.name,a);
        }else{
          need(['var','let'].includes(s.k)&&scalar(s)&&!b.has(s.name)&&!decl.has(s.name));
          b.set(s.name,read(s.e,b));
        }
      }
      return b;
    }
    const out=block(steps,new Map(base),0);
    post=states.map(k=>out.get(k));
    if(post.every((v,i)=>v.lo>=ranges[i].lo&&v.hi<=ranges[i].hi)){
      converged=true;break;
    }
    ranges=post.map((v,i)=>value('',min(v.lo,ranges[i].lo),max(v.hi,ranges[i].hi)));
  }
  need(converged);
  const finish=new Map(args);
  states.forEach((k,i)=>finish.set(k,value(ids[i],ranges[i].lo,ranges[i].hi)));
  if(add){
    const seed=seeds.get(add.name);
    finish.set(add.name,value('cjTotal',seed.lo+min(0n,inc.lo)*count.hi,
      seed.hi+max(0n,inc.hi)*count.hi));
  }
  lines=suffix;
  const result=read(ret.e,finish);
  const xs=['// Exact cycle jump over a deterministic integer transition.',...prefix,
    'uint64_t cjLeft = uint64_t('+count.id+'), cjWindow = 1, cjLength = 0;'];
  for(const [i,k] of states.entries())
    xs.push('int64_t '+ids[i]+' = '+seeds.get(k).id+', cjSaved'+i+' = '+ids[i]+';');
  if(add)xs.push('int64_t cjTotal = '+seeds.get(add.name).id+', cjBase = cjTotal;');
  xs.push('while (cjLeft) {',...body.map(s=>'    '+s));
  if(add)xs.push('    cjTotal += '+inc.id+';');
  // post may reference a bare previous state. Save simultaneous assignments.
  for(const [i,v] of post.entries())xs.push('    const int64_t cjNext'+i+' = '+v.id+';');
  ids.forEach((id,i)=>xs.push('    '+id+' = cjNext'+i+';'));
  xs.push('    --cjLeft; ++cjLength;',
    '    if (cjLeft >= cjLength && '+ids.map((id,i)=>id+' == cjSaved'+i).join(' && ')+') {');
  if(add)xs.push('        cjTotal = int64_t(__int128(cjTotal) + (__int128(cjTotal) - cjBase) * (cjLeft / cjLength));');
  xs.push('        cjLeft %= cjLength;',
    '    } else if (cjLength == cjWindow) {',
    '        cjWindow *= 2; cjLength = 0;');
  ids.forEach((id,i)=>xs.push('        cjSaved'+i+' = '+id+';'));
  if(add)xs.push('        cjBase = cjTotal;');
  xs.push('    }','}',...suffix,'const int64_t foldResult = '+result.id+';');
  return {xs,info:{kind:'cycle-jump',states:states.length,additive:!!add,
    recursive:!!loop.lowered||setup.some(s=>s.original===fn.name),helpers:[...called]}};
}

module.exports=function cycleJump(fn,env,line,lit,functions=[fn],details){
  if(fn.body.at(-2)?.k!=='while'||fn.body.at(-1)?.k!=='return')return false;
  try{
    const {xs,info}=plan(fn,env,lit,functions);
    xs.forEach(line);
    if(details)Object.assign(details,info);
    return true;
  }catch(e){
    if(e===no)return false;
    throw e;
  }
};
