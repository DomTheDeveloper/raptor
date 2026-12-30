'use strict';

// Recognize a finite transition from the checked AST. Evaluate exactly one
// trip for every possible incoming state. The clock and the incoming sum
// stay symbolic, so a successful enumeration proves independence from both.
const MAX=(1n<<63n)-1n,MIN=-MAX-1n;
const decline=Symbol('keep ordinary lowering');
function need(ok){if(!ok)throw decline}
const min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
const integer=x=>typeof x==='bigint';
const literal=(e,x)=>e?.k==='num'&&e.v===x;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.check&&!x.act&&!x.path&&
  !x.fit&&!x.rc&&!x.view&&!x.hands&&!x.nonzero&&!x.changed&&!x.out&&!x.need&&
  x.low==null&&x.high==null&&x.floor==null&&x.ceiling==null;
const scalar=x=>plain(x)&&x.type==='int'&&(!x.declaration||x.declaration==='int'||
  x.domain&&typeof x.declaration==='string'&&x.declaration.startsWith('int['));
const pure=f=>scalar(f)&&!f.domain&&f.mode==='finite'&&!f.unit&&!f.maybe&&!f.deep&&!f.fields&&
  !f.externalIO&&!f.service&&!f.resources&&!f.risky&&!f.probe&&!f.gives&&!f.when&&
  !f.requires?.length&&!f.assertions?.length&&!f.failures?.length&&!f.pacts?.length&&
  !f.handled?.length&&!f.demands?.length&&Array.isArray(f.body)&&
  Array.isArray(f.params)&&f.params.length<=32&&f.params.every(scalar);
const callable=e=>plain(e)&&e.k==='call'&&Array.isArray(e.args)&&
  (!e.fits||Array.isArray(e.fits)&&e.fits.every(xs=>!xs||Array.isArray(xs)&&xs.every(c=>c&&!c.check)));

function discover(fn,functions){
  need(Array.isArray(functions)&&fn===functions.at(-1)&&pure(fn)&&fn.params.length===2&&
    fn.params.every(p=>p.domain?.[0]===0n&&integer(p.domain[1])&&p.domain[1]>=0n&&p.domain[1]<=MAX));
  need(fn.body.at(-2)?.k==='while'||fn.body.at(-1)?.e?.k==='call');
  need(functions.every(pure));
  const defs=new Map(functions.map(f=>[f.name,f])),helpers=new Set();
  need(defs.size===functions.length);
  // Bound compile-time work even when a step calls a helper with a loop.
  let fuel=1<<20;
  const tick=()=>need(--fuel>=0);
  function inspect(xs,writes,depth=0){
    need(depth<=32&&Array.isArray(xs));
    for(const s of xs){
      tick();need(plain(s));
      switch(s.k){
        case 'if':inspect(s.yes,writes,depth+1);inspect(s.no,writes,depth+1);break;
        case 'while':inspect(s.body,writes,depth+1);break;
        case 'var':case 'let':need(scalar(s));break;
        case 'set':writes.add(s.name);break;
        case 'return':break;
        default:throw decline;
      }
    }
  }
  for(const f of functions)inspect(f.body,new Set());

  // A symbolic value is always base + a known offset. No test, nonlinear
  // operation or state update can consume such a value. Intersect the
  // admissible incoming sums at every intermediate, including e.g. the
  // first addition of (total + x) - y before any cancellation takes place.
  const sum={lo:MIN,hi:MAX},clock={};
  function within(v,domain){
    const [lo,hi]=domain||[MIN,MAX];
    if(integer(v))need(v>=lo&&v<=hi);
    else if(v.input)need(v.input.domain[0]>=lo&&v.input.domain[1]<=hi);
    else if(v.base===sum){
      sum.lo=max(sum.lo,lo-v.delta);sum.hi=min(sum.hi,hi-v.delta);
    }else need(v.base===clock&&clock.lo+v.delta>=lo&&clock.hi+v.delta<=hi);
    return v;
  }
  function binary(x,op,y){
    if(!integer(x)||!integer(y)){
      if(integer(x)&&op==='+')[x,y]=[y,x];
      need(x.base&&integer(y)&&(op==='+'||op==='-'));
      return within({base:x.base,delta:x.delta+(op==='+'?y:-y)});
    }
    switch(op){
      case '+':return within(x+y);
      case '-':return within(x-y);
      case '*':return within(x*y);
      case '/':case '%':
        need(y!==0n&&(x!==MIN||y!==-1n));
        return op==='/'?x/y:x%y;
      case '==':return BigInt(x===y);
      case '!=':return BigInt(x!==y);
      case '<':return BigInt(x<y);
      case '>':return BigInt(x>y);
      case '<=':return BigInt(x<=y);
      case '>=':return BigInt(x>=y);
      default:throw decline;
    }
  }
  function bind(env,d,v){
    need(env.size<128&&!env.has(d.name));
    env.set(d.name,{decl:d,value:within(v,d.domain)});
  }
  function call(e,values){
    const f=defs.get(e.name);
    need(f&&values.length===f.params.length);
    helpers.add(e.name);
    const env=new Map();
    f.params.forEach((p,i)=>bind(env,p,values[i]));
    return {f,env};
  }
  function read(e,env,depth=0){
    tick();need(depth<=64&&plain(e));
    const child=a=>read(a,env,depth+1);
    switch(e.k){
      case 'num':need(integer(e.v));return within(e.v);
      case 'name':{
        const v=env.get(e.name)?.value;
        need(v!==undefined);return v;
      }
      case 'logic':{
        const a=child(e.a);
        need(integer(a)&&(e.op==='and'||e.op==='or'));
        return (a===0n)===(e.op==='and')?a:child(e.b);
      }
      case 'binary':return binary(child(e.a),e.op,child(e.b));
      case 'call':{
        need(callable(e));
        const vs=e.args.map(child);
        if(e.name==='min'||e.name==='max'){
          need(vs.length===2&&vs.every(integer));
          return (e.name==='min'?min:max)(...vs);
        }
        if(e.name==='bits'||e.name==='sbits'){
          need(vs.length===1&&integer(vs[0]));
          const x=vs[0],a=x<0n?~x:x;
          return a?BigInt(a.toString(2).length)+(x<0n||e.name==='sbits'?1n:0n):1n;
        }
        const callee=call(e,vs);
        const result=block(callee.f.body,callee.env,depth+1);
        need(result!==undefined);return result;
      }
      default:throw decline;
    }
  }
  function block(xs,env,depth=0){
    need(depth<=64);
    for(const s of xs){
      tick();
      const value=()=>read(s.e,env,depth+1);
      const test=()=>{const v=value();need(integer(v));return v!==0n};
      // A nested scope shares existing cells, with fresh loop temporaries.
      const nested=body=>block(body,new Map(env),depth+1);
      switch(s.k){
        case 'var':case 'let':bind(env,s,value());break;
        case 'set':{
          const c=env.get(s.name);
          need(c?.decl.k==='var');
          c.value=within(value(),c.decl.domain);break;
        }
        case 'if':{
          const r=nested(test()?s.yes:s.no);
          if(r!==undefined)return r;
          break;
        }
        case 'while':
          while(test()){
            const r=nested(s.body);
            if(r!==undefined)return r;
          }
          break;
        case 'return':return value();
        default:throw decline;
      }
    }
  }

  // Follow a pure forwarding call, e.g. walk(count, seed, 0). Evaluate
  // lowered recursion in source order so simultaneous arguments are saved
  // before any of the corresponding loop variables are overwritten.
  let f=fn,env=new Map();
  fn.params.forEach(p=>bind(env,p,{input:p}));
  const declarations=xs=>xs.length<=32&&xs.every(s=>s.k==='let'||s.k==='var');
  for(let i=0;f.body.at(-2)?.k!=='while';i++){
    const r=f.body.at(-1),pre=f.body.slice(0,-1);
    need(i<8&&r?.k==='return'&&callable(r.e)&&declarations(pre));
    block(pre,env);
    const e=r.e;
    ({f,env}=call(e,e.args.map(a=>read(a,env))));
  }
  const loop=f.body.at(-2),ret=f.body.at(-1),setup=f.body.slice(0,-2);
  need(ret?.k==='return'&&declarations(setup));
  block(setup,env);
  const test=loop.e;
  need(plain(test)&&test.k==='binary'&&plain(test.a)&&plain(test.b));
  const writes=new Set();
  inspect(loop.body,writes);
  // Orient the comparison towards the unique mutable counter. Both
  // 0 <= i < n and 1 <= i <= n perform exactly n trips.
  const reversed=test.a.k!=='name'||!writes.has(test.a.name);
  const [counter,bound]=reversed?[test.b,test.a]:[test.a,test.b];
  const op=reversed?({'<':'>','>':'<','<=':'>=','>=':'<=','!=':'!='})[test.op]:test.op;
  const timer=counter.name,start=env.get(timer),up=bound.k==='name';
  need(counter.k==='name'&&start?.decl.k==='var'&&writes.has(timer));
  if(up)need(!writes.has(bound.name)&&
    ((op==='<'||op==='!=')&&start.value===0n||op==='<='&&start.value===1n));
  else need((op==='>'||op==='!=')&&literal(bound,0n)||op==='>='&&literal(bound,1n));
  const n=(up?env.get(bound.name)?.value:start.value)?.input;
  need(n&&n.domain[1]>0n);
  const limit=n.domain[1],seed=fn.params.find(p=>p!==n);
  need(seed.domain[1]<=4095n);
  clock.lo=up?start.value:1n;clock.hi=clock.lo+limit-1n;

  let output=ret.e;
  // The recursion lowering may append + 0 for a zero base case.
  if(plain(output)&&output.k==='binary'&&output.op==='+'&&plain(output.b)&&literal(output.b,0n))
    output=output.a;
  need(plain(output)&&output.k==='name');
  const state=setup.filter(s=>s.k==='var'&&env.get(s.name).value.input===seed);
  need(state.length===1);
  const x=state[0].name,total=output.name,result=total===x?'state':'sum';
  need(result==='state'||(total!==timer&&env.get(total)?.decl.k==='var'&&env.get(total).value===0n));
  const next=[],weight=[];
  let low=0n,high=0n;
  for(let a=0n;a<=seed.domain[1];a++){
    const step=new Map();
    for(const [name,c] of env){
      // No original input or other mutable may leak into the transition.
      // A scratch cell is available only after this trip has defined it.
      let v=writes.has(name)||c.value.input?undefined:c.value;
      if(name===timer)v={base:clock,delta:0n};
      else if(name===x)v=a;
      else if(name===total)v={base:sum,delta:0n};
      step.set(name,{decl:c.decl,value:v});
    }
    need(block(loop.body,step)===undefined);
    const t=step.get(timer).value,b=step.get(x).value,s=step.get(total).value;
    need(t?.base===clock&&t.delta===(up?1n:-1n)&&integer(b)&&b>=0n&&b<=seed.domain[1]);
    need(result==='state'||s?.base===sum);
    // The state-only form telescopes: seed + sum(next - current).
    const w=result==='state'?b-a:s.delta;
    within(w);
    next.push(Number(b));weight.push(String(w));
    low=min(low,w);high=max(high,w);
  }
  // At entry to any trip at most limit-1 weights have been applied.
  // For a state result every partial sum is itself a difference of states.
  if(result==='sum'){
    need(low*(limit-1n)>=sum.lo&&high*(limit-1n)<=sum.hi);
    need(low*limit>=MIN&&high*limit<=MAX);
  }
  return {next,weight,limit:String(limit),seed:seed.name,count:n.name,result,
    recursive:!!(loop.self||loop.lowered),helpers:[...helpers]};
}

module.exports=function orbitPlan(fn,functions=[fn]){
  try{return discover(fn,functions)}
  catch(e){if(e===decline)return null;throw e}
};
