'use strict';
// A repeated scan modifies a table and a histogram through a pure helper.
// Prove that counters are only incremented, never observed. Snapshot both
// arrays before each trip. If table state is unchanged, the same successful
// trip must recur with the same increments. Scale them, checking overflow.
// If the table keeps changing, the original loop just runs to completion.
const MAX=(1n<<63n)-1n;
const pure=e=>e&&!e.flow&&!e.wraps&&!e.within&&!e.num&&!e.check&&!e.act;
const name=(e,n)=>pure(e)&&e.k==='name'&&e.name===n;
const op=(e,o)=>pure(e)&&e.k==='binary'&&e.op===o;
function histogram(f){
  if(!f||f.requires.length||f.params.length<2||f.service||f.deep)return false;
  const [table,count,...rest]=f.params;
  if(!table.changed||!count.changed||!table.exact||!count.exact||table.cells||count.cells||
     rest.some(p=>p.type!=='int'))return false;
  let adds=0;
  function read(e){
    if(!pure(e))return false;
    if(e.k==='num')return true;
    if(e.k==='name')return e.name!==count.name;
    if(e.k==='index')return e.name===table.name&&!e.more&&read(e.index);
    return (e.k==='binary'||e.k==='logic')&&read(e.a)&&read(e.b);
  }
  function step(x){
    if(!pure(x))return false;
    if(x.k==='for')return !x.from&&x.body.every(step);
    if(x.k==='if')return read(x.e)&&x.yes.every(step)&&x.no.every(step);
    if(x.k==='put'){
      if(x.name===table.name)return read(x.e)&&read(x.index);
      if(x.name!==count.name||!op(x.e,'+')||!pure(x.index)||x.index.k!=='name')return false;
      const {a,b}=x.e;
      if(!pure(a)||a.k!=='index'||a.more||a.name!==count.name||!name(a.index,x.index.name)||
         !pure(b)||b.k!=='num'||b.v<0n)return false;
      adds++;return true;
    }
    return ['let','return','var','set'].includes(x.k)&&read(x.e);
  }
  return f.body.every(step)&&adds>0;
}

module.exports=function counts(s,env,fresh,line,fn,functions){
  if(fn!==functions.at(-1)||!fn.body.includes(s)||!s.counter||!op(s.e,'<'))return null;
  const k=s.counter.name,end=s.e.b,t=s.body.at(-1),idx=env.get(k),stop=env.get(end.name);
  if(!name(s.e.a,k)||!pure(end)||end.k!=='name'||k===end.name||!stop||stop.size||
     stop.hi>MAX||stop.lo<0n||!idx?.decl?.counts||idx.hi>MAX||
     !pure(t)||t.k!=='set'||t.name!==k||!op(t.e,'+')||!name(t.e.a,k)||
     !pure(t.e.b)||t.e.b.k!=='num'||t.e.b.v!==1n)return null;
  const calls=[],seen=new Set();
  function read(e){
    if(!pure(e))return false;
    if(e.k==='num')return true;
    if(e.k==='name'){seen.add(e.name);return e.name!==k}
    if(e.k==='call'){
      if(e.args.length<2||!e.args.slice(0,2).every(a=>pure(a)&&a.k==='name'))return false;
      calls.push(e);return e.args.slice(2).every(read);
    }
    return (e.k==='binary'||e.k==='logic')&&read(e.a)&&read(e.b);
  }
  function step(x){
    if(!pure(x))return false;
    if(x.k==='for')return x.from&&env.get(x.from)?.type==='uint8_t'&&x.body.every(step);
    if(x.k==='if')return read(x.e)&&x.yes.every(step)&&x.no.every(step);
    if(x.k==='return')return read(x.e);
    return ['var','let','set'].includes(x.k)&&!env.has(x.name)&&read(x.e);
  }
  if(!s.body.slice(0,-1).every(step)||!calls.length)return null;
  const call=calls[0],h=functions.find(g=>g.name===call.name);
  const [a,b]=call.args.map(x=>x.name);
  if(a===b||seen.has(b)||!histogram(h)||!calls.every(c=>c.name===call.name&&
       c.args[0].name===a&&c.args[1].name===b))return null;
  const arrays=[a,b].map(n=>env.get(n));
  for(const [j,n] of [a,b].entries()){
    const x=arrays[j],d=fn.body.find(y=>y.k==='array'&&y.name===n);
    if(!d||d.cells||d.blank||!x?.own||x.packed||x.room||x.type!=='int64_t'||
       x.size.lo!==x.size.hi||x.size.lo<1n||x.size.hi>1024n||
       x.size.lo!==BigInt(h.params[j].exact))return null;
  }
  const [table,count]=arrays.map(x=>x.id),[n,m]=arrays.map(x=>x.size.lo);
  const prev=fresh(),base=fresh(),j=fresh(),same=fresh();
  line('// stable histogram state');
  line('int64_t '+prev+'['+n+'], '+base+'['+m+'];');
  const each=size=>'for (int '+j+'=0; '+j+'<'+size+'; ++'+j+') ';
  line(each(n)+prev+'['+j+']='+table+'['+j+'];');
  line(each(m)+base+'['+j+']='+count+'['+j+'];');
  return ()=>{
    line('bool '+same+'=true;');
    line(each(n)+same+' &= '+prev+'['+j+']=='+table+'['+j+'];');
    line('if ('+same+' && '+idx.id+' >= 0 && '+idx.id+' < '+stop.id+') {');
    line('    '+each(m)+'{');
    line('        __int128 now='+count+'['+j+'];');
    line('        __int128 total=now+(now-'+base+'['+j+'])*('+stop.id+'-'+idx.id+');');
    line('        if (total>INT64_MAX || total<INT64_MIN) return false;');
    line('        '+count+'['+j+']=int64_t(total);');
    line('    }');
    line('    '+idx.id+'='+stop.id+';');
    line('}');
  };
};
