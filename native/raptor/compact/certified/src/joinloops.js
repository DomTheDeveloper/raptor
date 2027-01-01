'use strict';
// Build one synthetic indexed loop, then let the existing vectorizer prove
// reductions, lane widths and accumulator bounds. Nothing is emitted until
// the complete candidate (including the return expression) passes.
const vectorize=require('./loopvector');
const miss=Symbol('keep separate scans');
function need(condition){if(!condition)throw miss}
const plain=x=>x&&!x.path&&!x.flow&&!x.num&&!x.fit&&!x.auto&&!x.wraps&&
  !x.check&&!x.within&&!x.nonzero&&!x.act&&!x.hands&&!x.view;
const free=x=>plain(x)&&x.type==='int'&&(!x.declaration||x.declaration==='int')&&
  !x.domain&&x.low==null&&x.high==null&&x.floor==null&&x.ceiling==null;
const ref=(e,n)=>plain(e)&&e.k==='name'&&e.name===n;
const op=(e,k)=>plain(e)&&e.k==='binary'&&e.op===k;
const num=(e,n)=>plain(e)&&e.k==='num'&&e.v===n;
const literal=v=>({k:'num',v});
const name=n=>({k:'name',name:n});

function prepare(fn,env,cli){
  const header=[],body=[],sources=new Set(),owners=new Map();
  const outer=new Set(),pos=Symbol('joined position');
  let scans=0, counter;
  // Fresh symbols isolate iteration locals even when successive source
  // loops reuse the same names. Hoisted initializers cannot read a state
  // already modified by an earlier scan.
  function copy(e,scope,hoist=false){
    need(plain(e));
    const child=x=>copy(x,scope,hoist);
    switch(e.k){
      case 'num': return e;
      case 'name':
        need(!hoist||!owners.has(e.name));
        return scope.has(e.name)?{...e,name:scope.get(e.name)}:e;
      case 'binary': case 'logic': return {...e,a:child(e.a),b:child(e.b)};
      case 'call':
        need(['min','max','len'].includes(e.name));
        return {...e,args:e.args.map(child)};
      case 'index':
        need(!hoist&&sources.has(e.name)&&!scope.has(e.name));
        return {...e,index:child(e.index)};
      default: throw miss;
    }
  }
  function append(stmts,scope){
    return stmts.map(s=>{
      need(plain(s));
      const e=copy(s.e,scope);
      if(s.k==='if')return {...s,e,yes:append(s.yes,new Map(scope)),no:append(s.no,new Map(scope))};
      if(s.k==='set'){
        if(scope.has(s.name)){
          need(scope.get(s.name)!==pos);
          return {...s,e,name:scope.get(s.name)};
        }
        need(outer.has(s.name)&&(!owners.has(s.name)||owners.get(s.name)===scans));
        owners.set(s.name,scans);
        return {...s,e};
      }
      need((s.k==='let'||s.k==='var')&&free(s)&&!scope.has(s.name)&&
        !outer.has(s.name)&&!env.has(s.name));
      const id=Symbol(s.name);
      scope.set(s.name,id);
      return {...s,e,name:id};
    });
  }

  for(const s of fn.body.slice(0,-1)){
    need(plain(s)&&(!counter||s.k==='while'));
    if(s.k==='let'||s.k==='var'){
      need(free(s)&&!outer.has(s.name)&&!env.has(s.name));
      if(s.counts){
        need(s.k==='var'&&num(s.e,0n));
        counter=s;
      }else{
        header.push({...s,e:copy(s.e,new Map(),true)});
        outer.add(s.name);
      }
      continue;
    }
    need(++scans<=8);
    const scope=new Map(), before=owners.size;
    let source, statements=s.body;
    if(s.k==='for'){
      need(s.from&&!s.at&&!env.has(s.name)&&!outer.has(s.name));
      source=s.from;
      const id=Symbol(s.name);
      scope.set(s.name,id);
      body.push({k:'let',type:'int',name:id,e:{k:'index',name:source,index:name(pos)}});
    }else{
      need(s.k==='while'&&counter);
      const n=counter.name,test=s.e,step=s.body.at(-1);
      // Verify the executed 0 ..< len(array) progression; metadata alone
      // does not justify replacing an arbitrary while loop.
      need(op(test,'<')&&ref(test.a,n)&&plain(test.b)&&test.b.k==='call'&&
        test.b.name==='len'&&test.b.args.length===1&&plain(test.b.args[0])&&
        test.b.args[0].k==='name'&&plain(step)&&step.k==='set'&&step.name===n&&
        op(step.e,'+')&&ref(step.e.a,n)&&num(step.e.b,1n));
      source=test.b.args[0].name;
      scope.set(n,pos);
      statements=s.body.slice(0,-1);
      counter=null;
    }
    need(env.get(source)?.size);
    sources.add(source);
    body.push(...append(statements,scope));
    need(owners.size>before);
  }
  need(scans>=2&&!counter);
  const [primary,...rest]=sources;
  // A different trip count would either skip a suffix or overread it.
  // Exact retry handles unequal lengths; standalone kernels have no retry.
  need(!cli||!rest.length);
  const checks=[], len=env.get(primary).size;
  for(const other of rest){
    const size=env.get(other).size;
    need(len.lo<=size.hi&&size.lo<=len.hi);
    if(len.id!==size.id)checks.push('if ('+len.id+' != '+size.id+') return false;');
    if(size.hi<len.hi)checks.push('if ('+size.id+' > '+size.hi+') return false;');
  }
  header.push({k:'var',counts:true,type:'int',name:pos,e:literal(0n)});
  body.push({k:'set',name:pos,e:{k:'binary',op:'+',a:name(pos),b:literal(1n)}});
  const test={k:'binary',op:'<',a:name(pos),b:{k:'call',name:'len',args:[name(primary)]}};
  const joined={...fn,body:[...header,{k:'while',e:test,body},fn.body.at(-1)]};
  return {joined,checks,scans};
}

module.exports=function joinLoops(fn,env,emit,cli=false){
  if(fn.mode!=='finite'||fn.service||fn.resources||fn.risky||fn.probe||
     fn.pacts?.length||fn.body.length<4||fn.body.at(-1)?.k!=='return'||
     !fn.params.some(p=>env.get(p.name)?.size)||
     fn.body.filter(s=>s.k==='for'||s.k==='while').length<2)return false;
  try{
    const {joined,checks,scans}=prepare(fn,env,cli);
    const lines=[];
    if(!vectorize(joined,env,x=>lines.push(x),cli))return false;
    emit('// Raptor joined '+scans+' independent scans.');
    checks.forEach(emit);
    lines.forEach(emit);
    return true;
  }catch(error){if(error===miss)return false;throw error}
};
