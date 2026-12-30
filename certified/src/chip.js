'use strict';
// Discover a straight-line composition of checked, side-effect free scalar
// functions. Rebuild each specialized graph from source on every invocation.
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const E=require('./engine'),discover=require('./orbitplan'),rtl=require('./orbitrtl');
const hash=s=>crypto.createHash('sha256').update(s).digest('hex');
function need(v,msg){if(!v)throw Error(msg)}
const word=x=>typeof x==='bigint'&&BigInt.asIntN(64,x)===x;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.check&&!x.act&&!x.path&&
  !x.fit&&!x.rc&&!x.view&&!x.hands&&!x.nonzero&&!x.changed&&!x.out&&!x.need&&
  x.low==null&&x.high==null&&x.floor==null&&x.ceiling==null;
function plan(src){
  const fns=E.take(src),entry=fns.at(-1);
  const scalar=x=>plain(x)&&x.type==='int'&&!x.domain&&x.declaration==='int';
  const pure=f=>scalar(f)&&f.mode==='finite'&&!f.unit&&!f.maybe&&!f.fields&&
    !f.deep&&!f.service&&!f.externalIO&&!f.resources&&!f.risky&&
    !f.probe&&!f.gives&&!f.when&&!f.requires?.length&&!f.failures?.length&&
    !f.assertions?.length&&!f.pacts?.length&&!f.handled?.length&&!f.demands?.length;
  need(pure(entry),'Expected a pure total integer entry');
  need(entry.params.length===2&&entry.params.every(p=>plain(p)&&p.type==='int'&&
    p.domain?.every(word)&&p.domain[0]>=0n&&p.domain[0]<=p.domain[1]),
    'Expected two bounded nonnegative signed-word inputs');
  const graphs=new Map(),units=[],ids=new Map(),seen=new Map(),calls=[],stack=new Set();
  // An overflow is observable even when a later operation discards the
  // intermediate. Require signed-word safety before emitting the hardware.
  const ranges=new Map(entry.params.map((p,i)=>['arg'+i,p.domain]));
  const min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
  function bounds(v){
    if(typeof v==='string')return ranges.get(v);
    const x=BigInt(v.imm);
    return [x,x];
  }
  function infer(op,lhs,rhs,g){
    const [a,b]=bounds(lhs),[c,d]=bounds(rhs);
    if(g){
      const size=BigInt(g.next.length);
      need(a>=0n&&b<=BigInt(g.limit)&&c>=0n&&d<size,'Unproved count or seed domain for '+op);
      if(g.result==='state')return [0n,size-1n];
      const weights=g.weight.map(BigInt);
      return [b*weights.reduce(min,0n),b*weights.reduce(max,0n)];
    }
    switch(op){
      case 'ADD':return [a+c,b+d];
      case 'ABS.DIFF':return [0n,max(b-c,d-a)];
      case 'SUB':return lhs===rhs?[0n,0n]:[a-d,b-c];
      case 'MIN':return [min(a,c),min(b,d)];
      case 'MAX':return [max(a,c),max(b,d)];
      case 'LT':case 'EQ':return [0n,1n];
      default:throw Error('Unknown operation '+op);
    }
  }
  let reuse=0,nodes=0;
  function graph(name){
    if(!graphs.has(name)){
      const index=fns.findIndex(f=>f.name===name);
      need(index>=0,'Unknown call '+name);
      const f=fns[index],s=discover(f,fns.slice(0,index+1));
      if(!s){graphs.set(name,null);return null}
      const graph={next:s.next,weight:s.weight,limit:s.limit,result:s.result};
      graphs.set(name,{graph,reverse:f.params[0].name!==s.count});
    }
    return graphs.get(name);
  }
  function issue(op,lhs,rhs,g=null){
    const key=g?hash(JSON.stringify(g)):op;
    if(!ids.has(key)){
      const id=units.length;
      need(id<16,'More than 16 distinct execution units');
      ids.set(key,id);
      units.push({id,op,...(g?{digest:key,graph:g}:{})});
    }
    const id=ids.get(key);
    // Reverse operand order only in the lookup key. Preserve the first
    // instruction's register order and distinguish ordered operations.
    const unordered=['ADD','MIN','MAX','EQ','ABS.DIFF'].includes(op);
    const k=JSON.stringify(unordered&&JSON.stringify(lhs)>JSON.stringify(rhs)?
      [id,rhs,lhs]:[id,lhs,rhs]);
    if(seen.has(k)){reuse++;return seen.get(k)}
    const name='v'+calls.length;
    const interval=infer(op,lhs,rhs,g);
    need(interval.every(word),'Unproved signed-word range for '+op+' at '+name);
    ranges.set(name,interval);
    calls.push([name,id,lhs,rhs]);seen.set(k,name);
    return name;
  }
  let expanded=0;
  function invoke(callee,args){
    const unit=graph(callee);
    if(unit){
      const {graph:g,reverse}=unit;
      need(args.length===2,'Expected two operands');
      return issue(g.result==='state'?'STATE.ADVANCE':'ORBIT.SUM',args[+reverse],args[+!reverse],g);
    }
    const f=fns.find(x=>x.name===callee);
    need(pure(f)&&f.params.length===args.length&&!stack.has(f)&&stack.size<32,
      'Expected a pure scalar helper or recognized recurrence');
    if(f!==entry)expanded++;
    const locals=new Map(),vars=new Set();
    f.params.forEach((p,i)=>{
      const [lo,hi]=bounds(args[i]);
      need(scalar(p)||plain(p)&&p.type==='int'&&p.domain?.every(word)&&
        p.domain[0]<=lo&&hi<=p.domain[1],'Unproved helper input range');
      locals.set(p.name,args[i]);
    });
    stack.add(f);
    let output;
    for(const s of f.body){
      need(plain(s)&&output===undefined,'Unsupported statement or early return');
      const v=expr(s.e,locals);
      if(s.k==='return')output=v;
      else if((s.k==='let'||s.k==='var')&&scalar(s)&&!locals.has(s.name)){
        locals.set(s.name,v);if(s.k==='var')vars.add(s.name);
      }else if(s.k==='set'&&vars.has(s.name))locals.set(s.name,v);
      else throw Error('Expected scalar assignments and a final return');
    }
    stack.delete(f);
    need(output!==undefined,'Missing helper return');
    return output;
  }
  const ops=new Map([['+','ADD'],['-','SUB'],['<','LT'],['==','EQ']]);
  const pair=(e,n)=>plain(e)&&e.k==='call'&&e.name===n&&e.args.length===2;
  function expr(x,locals){
    need(++nodes<=512&&plain(x),'Unsupported expression or chip budget exceeded');
    if(x.k==='name'&&locals.has(x.name))return locals.get(x.name);
    if(x.k==='num'&&word(x.v))return {imm:String(x.v)};
    const get=e=>expr(e,locals);
    if(x.k==='binary'&&x.op==='-'&&pair(x.a,'max')&&pair(x.b,'min')){
      const [a,b]=x.a.args.map(get),[c,d]=x.b.args.map(get);
      const same=(u,v)=>JSON.stringify(u)===JSON.stringify(v);
      if(same(a,c)&&same(b,d)||same(a,d)&&same(b,c))return issue('ABS.DIFF',a,b);
      return issue('SUB',issue('MAX',a,b),issue('MIN',c,d));
    }
    if(x.k==='binary'&&ops.has(x.op))return issue(ops.get(x.op),get(x.a),get(x.b));
    if(x.k==='call'){
      const args=x.args.map(get);
      if(['min','max'].includes(x.name)){
        need(args.length===2,'Expected a binary min or max');
        return issue(x.name.toUpperCase(),...args);
      }
      return invoke(x.name,args);
    }
    throw Error('Unsupported chip expression '+x.k);
  }
  const output=invoke(entry.name,['arg0','arg1']);
  need(output!==undefined&&calls.length>0,'Expected a nonempty custom instruction schedule');
  return {version:1,source_sha256:hash(src),entry:entry.name,inputs:entry.params.map(
    p=>({name:p.name,lo:String(p.domain[0]),hi:String(p.domain[1])})),units,calls,output,reuse,expanded,
    ranges:Object.fromEntries([...ranges].map(([name,pair])=>[name,pair.map(String)]))};
}
module.exports=plan;
if(require.main===module){
  try{
    const [source,dir]=process.argv.slice(2);
    const raw=fs.readFileSync(source);
    const p=plan(new TextDecoder('utf-8',{fatal:true}).decode(raw));
    p.source_sha256=hash(raw);
    for(const u of p.units)if(u.graph){
      const code=rtl(u.graph).replace('module raptor_orbit_sum(', 'module raptor_unit_'+u.id+'(');
      fs.writeFileSync(path.join(dir,'unit'+u.id+'.v'),code,{flag:'wx'});
    }
    console.log(JSON.stringify(p));
  }catch(e){console.error(e.diagnostic?.message||e.message||String(e));process.exitCode=1}
}
