'use strict';
// Storage planning runs before the ordinary checker. These candidates never
// mark an assertion as counted. The checker must still discharge every bound.
const min = (a,b) => a < b ? a : b, max = (a,b) => a > b ? a : b;
const finite = x => typeof x === 'bigint';
const lit = n => n < 0n ? '('+n+')' : String(n);
const constant = n => ({lo:n, hi:n, code:lit(n), terms:new Map(), bias:n});
const full = a => finite(a?.lo) && finite(a?.hi);
const within = n => !finite(n) || n.toString(2).length <= 4096;
const variable = (name,lo,hi) => ({lo,hi,code:name,terms:new Map([[name,1n]]),bias:0n});
function linear(a,b,factor) {
  if (!a.terms || !b.terms) return {};
  const terms = new Map(a.terms);
  for (const [x,v] of b.terms) {
    const n = (terms.get(x)||0n)+factor*v;
    if (!n) terms.delete(x); else terms.set(x,n);
  }
  return {terms,bias:a.bias+factor*b.bias};
}
function together(a,b,op) {
  return finite(a) && finite(b) ? op(a,b) : null;
}
function combine(a,b,op,ctx) {
  if (!a || !b || a.code.length+b.code.length>1500) return null;
  const r={code:'('+a.code+' '+op+' '+b.code+')'};
  if (op==='+' || op==='-') {
    const plus=op==='+', sign=plus?1n:-1n, add=(x,y)=>x+sign*y;
    r.lo=together(a.lo,plus?b.lo:b.hi,add);
    r.hi=together(a.hi,plus?b.hi:b.lo,add);
    Object.assign(r,linear(a,b,sign));
  } else if (op==='*') {
    if (!full(a)||!full(b)) {
      // Keep affine forms even without a global input bound. A coefficient
      // can cancel at the other endpoint of a range.
      const [c,x]=full(a)&&a.lo===a.hi?[a,b]:[b,a];
      if (!full(c)||c.lo!==c.hi||!/^([0-9]+|\(-[0-9]+\))$/.test(c.code))return null;
      const n=c.lo,scale=t=>finite(t)?n*t:null;
      if(n===0n)return {...constant(0n),code:r.code};
      r.lo=scale(n>0n?x.lo:x.hi);r.hi=scale(n>0n?x.hi:x.lo);
      Object.assign(r,linear(constant(0n),x,n));
    } else {
      const ends=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi];
      r.lo=ends.reduce(min);r.hi=ends.reduce(max);
      if (a.lo===a.hi || b.lo===b.hi) {
        const [n,x]=a.lo===a.hi?[a.lo,b]:[b.lo,a];
        Object.assign(r,linear(constant(0n),x,n));
        // A constant inferred from bounds may still be a variable in Lean.
      }
      if (!/^(\(-\d+\)|\d+)$/.test(a.code) && !/^(\(-\d+\)|\d+)$/.test(b.code))
        ctx.products.push([a,b,r]);
    }
  } else if (op==='min'||op==='max') {
    const pick=op==='min'?min:max;
    r.code='('+op+' '+a.code+' '+b.code+')';
    r.lo=together(a.lo,b.lo,pick);r.hi=together(a.hi,b.hi,pick);
    if (op==='min') r.hi=r.hi??a.hi??b.hi;
    else r.lo=r.lo??a.lo??b.lo;
  } else if ((op==='/'||op==='%') && finite(a.lo) && a.lo>=0n &&
             /^\d+$/.test(b.code) && b.lo>0n) {
    // Positive divisor and nonnegative dividend: truncation agrees with
    // Euclidean division. Other signs use the ordinary checker.
    r.lo=op==='%'?0n:a.lo/b.lo;
    r.hi=op==='%'?min(a.hi??b.lo,b.lo-1n):finite(a.hi)?a.hi/b.lo:null;
  } else return null;
  // Cancel shared variables before taking the maximum of a difference.
  if (r.terms) {
    let lo=r.bias,hi=r.bias;
    for (const [key,n] of r.terms) {
      const v=ctx.inputs.get(key);
      lo=together(lo,n>0n?v.lo:v.hi,(x,y)=>x+n*y);
      hi=together(hi,n>0n?v.hi:v.lo,(x,y)=>x+n*y);
    }
    if (finite(lo)) r.lo=finite(r.lo)?max(r.lo,lo):lo;
    if (finite(hi)) r.hi=finite(r.hi)?min(r.hi,hi):hi;
  }
  if (r.terms && (!within(r.bias)||[...r.terms.values()].some(v=>!within(v)))) return null;
  return within(r.lo)&&within(r.hi)?r:null;
}
function value(e,env,ctx) {
  if (!e || e.wraps || e.num || e.flow || e.within) return null;
  if (e.k==='name') return env.get(e.name);
  if (e.k==='num') return within(e.v)?constant(e.v):null;
  if (e.k==='call' && e.name==='len' && e.args[0]?.k==='name') return env.get('#'+e.args[0].name);
  if (e.k==='call' && ['min','max'].includes(e.name) && e.args.length===2)
    return combine(value(e.args[0],env,ctx),value(e.args[1],env,ctx),e.name,ctx);
  if (e.k==='binary') return combine(value(e.a,env,ctx),value(e.b,env,ctx),e.op,ctx);
  return null;
}
function analyze(fn) {
  const bounds=new WeakMap(), reports=[], env=new Map(), inputs=new Map();
  const ctx={inputs,products:[]};
  function bind(scope,name,lo,hi,line) {
    const v=variable('p'+inputs.size,lo,hi);
    scope.set(name,v);inputs.set(v.code,{...v,name,line});
  }
  for (const p of fn.params) {
    if (p.type==='int' && !p.num) bind(env,p.name,p.domain?.[0],p.domain?.[1],fn.line);
    else if (/^int\[\d+\]$/.test(p.type)) bind(env,'#'+p.name,BigInt(p.exact||0),BigInt(p.type.match(/\d+/)[0]),fn.line);
  }
  // Only direct, unconditional comparisons between inputs and literals.
  for (const s of fn.body) {
    if (s.k!=='require') break;
    let {a,b,op}=s.e;
    if (a?.k==='num') { [a,b]=[b,a];op=({'<':'>','>':'<','>=':'<=','<=':'>=','==':'=='})[op]; }
    const v=a?.k==='name' && env.get(a.name);
    if (!v || b?.k!=='num' || !within(b.v)) continue;
    if (['>','>=','=='].includes(op)) v.lo=max(v.lo??b.v,b.v+(op==='>'?1n:0n));
    if (['<','<=','=='].includes(op)) v.hi=min(v.hi??b.v,b.v-(op==='<'?1n:0n));
    Object.assign(inputs.get(v.code),v);
  }
  function visit(body,parent) {
    const local=new Map(parent);
    for(let i=0;i<body.length;i++){
      const s=body[i], init=body[i-1];
      if (s.k==='let') local.set(s.name,value(s.e,local,ctx));
      if (s.k==='var'||s.k==='array'||s.k==='set') local.delete(s.name);
      const inner=new Map(local);
      if (s.k==='for' && !s.from) bind(inner,s.name,s.start,s.start+BigInt(Math.max(s.count-1,0)),s.line);
      if (s.k==='while' && s.counter && init?.k==='var' && init.counts &&
          init.name===s.counter.name && s.e.k==='binary' && ['<','>'].includes(s.e.op) &&
          s.e.a.k==='name' && s.e.a.name===init.name) {
        const last=s.body.at(-1), up=s.e.op==='<';
        const start=value(init.e,local,ctx),stop=value(s.e.b,local,ctx);
        if (start && stop && last?.k==='set' && last.name===init.name &&
            last.e.k==='binary' && last.e.op===(up?'+':'-') &&
            last.e.a.k==='name' && last.e.a.name===init.name &&
            last.e.b.k==='num' && last.e.b.v>0n && last.e.b.v<=2147483647n){
          const [low,high]=up?[start,stop]:[stop,start];
          const delta=combine(high,low,'-',ctx),step=last.e.b.v;
          if (finite(delta?.hi)) {
            const count=max(0n,(delta.hi+step-1n)/step);
            if (count<=4000000n) {
              const report={line:s.line,start:start.code,stop:stop.code,
                step:String(up?step:-step),trips:Number(count)};
              const refs=new Set((start.code+' '+stop.code).match(/p\d+/g)||[]);
              report.inputs=Array.from(refs,k=>{
                const x=inputs.get(k);
                return {id:k,name:x.name,line:x.line,lo:x.lo?.toString(),hi:x.hi?.toString()};
              });
              report.products=ctx.products.filter(([a,b,r])=>start.code.includes(r.code)||stop.code.includes(r.code))
                .map(([a,b,r])=>[a.code,b.code,...[a.lo,a.hi,b.lo,b.hi,r.lo,r.hi].map(String)]);
              bounds.set(s,report.trips);reports.push(report);
              bind(inner,init.name,up?low.lo:finite(low.lo)?low.lo+1n:null,
                   !up?high.hi:finite(high.hi)?high.hi-1n:null,s.line);
            }
          }
        }
      }
      if (s.body) visit(s.body,inner);
      if (s.yes) {visit(s.yes,local);visit(s.no,local);}
      for (const arm of s.arms||[]) visit(arm.body,local);
    }
  }
  visit(fn.body,env);
  return {bounds,reports};
}

// Project a local list's length-changing operations into Raptor.Growth.Cmd.
// Leave unsupported updates out of certification, never out of execution.
function schedules(fn, analysis) {
  const plans=new Map(), indices=new Map();
  for(const s of fn.body) if(s.k==='vec' && ['list','snapshot'].includes(s.op) && (s.items||s.from) && !s.e)
    plans.set(s.name,{initial:s.items?.length,from:s.from,line:s.line});
  if (!plans.size) return plans;
  let serial=0;
  function index(body) {
    for(const s of body){
      if (analysis.bounds.has(s)) indices.set(s,serial++);
      for(const b of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)]) if(b) index(b);
    }
  }
  index(fn.body);
  const zero={op:'zero',cost:0};
  function project(body,n) {
    let result;
    for(const s of body) {
      let x;
      if(s.k==='vec' && s.name===n) {
        if(['list','snapshot'].includes(s.op) && s.line===plans.get(n).line) continue;
        if(s.op==='replace'||s.op==='freeze') continue;
        if(!['append','clear','pop'].includes(s.op))return false;
        x={op:s.op==='append'?'push':s.op,cost:s.op==='append'?1:0};
      } else if(s.k==='if') {
        const a=project(s.yes,n), b=project(s.no,n);
        if(a===false||b===false)return false;
        if(a||b)x={op:'branch',a:a||zero,b:b||zero,cost:Math.max(a?.cost||0,b?.cost||0)};
      } else if(s.body) {
        const a=project(s.body,n);
        if(a===false)return false;
        if(a){
          const count=analysis.bounds.get(s)??(s.k==='for'&&!s.from?s.count:undefined);
          if(!Number.isSafeInteger(count))return false;
          x={op:'loop',a,count,id:indices.get(s),cost:count*a.cost};
        }
      } else if(s.arms)return false;
      // Expression pops need to be tracked in evaluation order.
      if (s.e?.k==='call' && s.e.name==='pop') return false;
      if(x)result=result?{op:'seq',a:result,b:x,cost:result.cost+x.cost}:x;
    }
    return result;
  }
  for(const [n,p] of plans){
    const cmd=project(fn.body,n)??zero;
    if(!cmd || !Number.isSafeInteger(cmd.cost) || cmd.cost>4000000)plans.delete(n);
    else p.cmd=cmd;
  }
  return plans;
}
module.exports={analyze,schedules};
