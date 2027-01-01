'use strict';

// A canonical monomial is a sorted string of parameter tokens. The empty
// string names the constant. All compiler arithmetic here is over integers.
const decline=Symbol('keep the original expression');
const need=p=>{if(!p)throw decline};
const plain=x=>x&&!x.flow&&!x.num&&!x.within&&!x.wraps&&!x.check&&!x.act&&!x.path;
const local=x=>plain(x)&&x.type==='int'&&x.declaration==='int'&&!x.domain&&
  !x.fit&&!x.nonzero&&x.floor==null&&x.ceiling==null&&x.low==null&&x.high==null;
const min64=-(1n<<63n),max64=(1n<<63n)-1n,cap=1n<<256n;

function normalize(fn,env){
  const bindings=new Map(),mutable=new Set(),inputs=new Map();
  for(const [i,p] of fn.params.entries()){
    const v=env.get(p.name),key=String.fromCharCode(65+i);
    need(plain(p)&&p.type==='int'&&!p.fit&&!p.out&&!p.changed&&!bindings.has(p.name));
    // Use only bounds explicitly checked at the public or helper boundary.
    need(v&&p.domain&&p.domain[0]<=p.domain[1]&&v.lo>=p.domain[0]&&v.hi<=p.domain[1]);
    bindings.set(p.name,new Map([[key,1n]]));
    inputs.set(key,{id:v.id,lo:p.domain[0],hi:p.domain[1]});
  }
  let visits=0,operations=0,work=0;
  function add(out,key,n){
    need(++work<=4096&&key.length<=4);
    const v=(out.get(key)||0n)+n;
    need(v>-cap&&v<cap);
    if(v===0n)out.delete(key);else out.set(key,v);
    need(out.size<=64);
  }
  function expr(e){
    need(++visits<=256&&plain(e)&&!e.fit);
    if(e.k==='name'){need(bindings.has(e.name));return bindings.get(e.name)}
    if(e.k==='num'){need(typeof e.v==='bigint');const out=new Map();add(out,'',e.v);return out}
    need(e.k==='binary'&&['+','-','*','/'].includes(e.op));
    ++operations;
    const a=expr(e.a),b=expr(e.b),out=new Map();
    if(e.op==='*'){
      for(const [x,v] of a)for(const [y,w] of b)
        add(out,[...x,...y].sort().join(''),v*w);
    }else if(e.op==='/'){
      // Coefficient-wise divisibility makes truncation exact, even for
      // negative results. Never speculate if the divisor could be zero.
      need(b.size===1&&b.has(''));
      const d=b.get('');
      for(const [x,v] of a){need(v%d===0n);add(out,x,v/d)}
    }else{
      for(const [x,v] of a)add(out,x,v);
      for(const [y,w] of b)add(out,y,e.op==='+'?w:-w);
    }
    return out;
  }
  for(const s of fn.body.slice(0,-1)){
    if(s.k==='set')need(plain(s)&&!s.fit&&mutable.has(s.name));
    else{
      need(local(s)&&(s.k==='var'||s.k==='let')&&!bindings.has(s.name));
      if(s.k==='var')mutable.add(s.name);
    }
    bindings.set(s.name,expr(s.e));
  }
  const ret=fn.body.at(-1);
  need(plain(ret)&&ret.k==='return');
  const terms=new Map(expr(ret.e)),disp=terms.get('')||0n;
  terms.delete('');
  need(operations>=3&&terms.size<=2&&disp>=-2147483648n&&disp<=2147483647n);
  const pieces=[];
  let lo=disp,hi=disp;
  for(const [key,c] of terms){
    need(key.length===1&&c>=1n);
    const input=inputs.get(key);
    lo+=input.lo*c;hi+=input.hi*c;
    pieces.push({id:input.id,c});
  }
  // One physical input can occupy both base and index.
  if(pieces.length===1&&[3n,5n,9n].includes(pieces[0].c)){
    pieces[0].c-=1n;pieces.push({id:pieces[0].id,c:1n});
  }
  need(pieces.every(x=>[1n,2n,4n,8n].includes(x.c))&&
    (pieces.length<2||pieces.some(x=>x.c===1n)));
  need(lo>=min64&&hi<=max64&&(!fn.domain||lo>=fn.domain[0]&&hi<=fn.domain[1]));
  need(!ret.fit||Array.isArray(ret.fit)&&ret.fit.every(c=>!c.check&&
    (c.k==='over'?hi<=c.limit:c.k==='under'&&lo>=c.limit)));
  // Two 64-bit inputs with scales at most 8 and a 32-bit displacement
  // fit signed 128 at every step. Only narrow after proving the final range.
  return [String(disp),...pieces.map(x=>'__int128_t('+x.id+') * '+x.c)].join(' + ');
}
module.exports=function combine(fn,env,line,cli=false){
  if(fn.mode!=='finite'||fn.type!=='int'||!plain(fn)||fn.unit||fn.maybe||fn.service||
     fn.fields||fn.gives||fn.externalIO||fn.deep||fn.probe||fn.resources||fn.risky||
     fn.requires.length||fn.failures.length||fn.pacts?.length||fn.assertions?.length||
     fn.when||fn.hazards?.size||fn.nonzero||fn.floor!=null||fn.ceiling!=null||
     fn.low!=null||fn.high!=null||!fn.params.length||fn.params.length>12||
     fn.body.length>64||fn.body.at(-1)?.k!=='return')return false;
  try{
    const value=normalize(fn,env);
    line('// Raptor exact address expression');
    // Polynomial cancellation can eliminate a full-domain parameter entirely.
    for(const p of fn.params)line('(void)'+env.get(p.name).id+';');
    line('const int64_t foldResult = int64_t('+value+');');
    return true;
  }catch(e){if(e===decline)return false;throw e}
};
