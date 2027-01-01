'use strict';
const experimental=require('./experiments.js');
// A body that reads arguments only through small literal moduli has a
// finite product of residue domains. Interpret every tuple using checked integer operations before emitting any
// code. The caller still checks the original parameters and requirements.
const MIN=-(1n<<63n),MAX=(1n<<63n)-1n;
const skip=Symbol('not a small recurrence');
const need=ok=>{if(!ok)throw skip};
// A proved store constraint may still carry the checker's site metadata.
// Recheck the declared limits below. Never replace a live dynamic check.
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.check&&!x.act&&
  (!x.fit||Array.isArray(x.fit)&&x.fit.every(c=>!c.check&&['over','under','zero'].includes(c.k)));
const word=x=>{need(typeof x==='bigint'&&x>=MIN&&x<=MAX);return x};
function store(p,x){
  need((!p.nonzero||x!==0n)&&(!p.domain||x>=p.domain[0]&&x<=p.domain[1])&&
    x>=(p.floor??MIN)&&x<=(p.ceiling??MAX)&&x>=(p.low??MIN)&&x<=(p.high??MAX));
  return x;
}
function binary(op,a,b){
  switch(op){
    case '+':return word(a+b);
    case '-':return word(a-b);
    case '*':return word(a*b);
    case '/':case '%':
      need(b!==0n&&!(a===MIN&&b===-1n));
      return op==='/'?a/b:a%b;
    case '==':return a===b?1n:0n;
    case '!=':return a!==b?1n:0n;
    case '<':return a<b?1n:0n;
    case '<=':return a<=b?1n:0n;
    case '>':return a>b?1n:0n;
    case '>=':return a>=b?1n:0n;
    default:throw skip;
  }
}
// A multiplier can give a different numbering of the same residue classes.
// For x = q*m + r, its low word is (start[r] + q*step) mod 2^32.
// Check in unbounded arithmetic that even the last possible q stays in
// the starting bucket, without wrapping, and that all buckets are distinct.
function bucketAxis({input,mod}){
  const word=1n<<32n;
  if(input.hi>=word)return null;
  let size=1n,shift=32n;
  while(size<mod){size*=2n;shift--}
  const bucket=1n<<shift;
  for(let k=1n;k<mod&&k<=16n;k++){
    const c=(k*word+mod-1n)/mod;
    const drift=(input.hi/mod)*(c*mod%word);
    if(drift>=bucket)continue;
    const slots=[];
    for(let r=0n;r<mod;r++){
      const start=r*c%word;
      if(start+drift>=word||((start+drift)>>shift)!==(start>>shift))break;
      slots.push(Number(start>>shift));
    }
    if(BigInt(new Set(slots).size)===mod)return {slots,c,size,shift};
  }
  return null;
}
// For one bounded input each residue can span a short *range* of
// buckets. Cover the entire interval of possible low products. Holes
// are harmless. Overlap is legal only when both answers agree.
function coverAxis({input,mod},table,width){
  const word=1n<<32n;
  if(input.hi>=word||(mod&(mod-1n))===0n||width>16)return null;
  const c=(word+mod-1n)/mod,step=mod*c-word;
  const drift=(input.hi/mod)*step;
  let shift=32n,size=1n;
  while(size<mod){size*=2n;shift--}
  for(;size*BigInt(width)<=65536n && size<4n*mod;size*=2n,shift--){
    if((drift>>shift)>2n)break;
    const values=Array(Number(size));
    let ok=true;
    for(let r=0n;ok&&r<mod;r++){
      const start=r*c,end=start+drift;
      if(end>=word)return null;
      const v=table[Number(r)];
      for(let j=Number(start>>shift);j<=Number(end>>shift);j++){
        if(values[j]!==undefined&&values[j]!==v){ok=false;break}
        values[j]=v;
      }
    }
    if(ok)return {values:Array.from(values,v=>v??0n),
      index:'(uint32_t(uint32_t('+input.id+') * '+c+'u) >> '+shift+')'};
  }
  return null;
}
function bucketTable(axes,table,width){
  if(axes.length===1)return coverAxis(axes[0],table,width);
  if(axes.length!==2||axes.some(a=>(a.mod&(a.mod-1n))===0n))return null;
  const [low,high]=axes.map(bucketAxis);
  if(!low||!high||low.size*high.size*BigInt(width)>8192n*8n)return null;
  const values=Array(Number(low.size*high.size)).fill(0n);
  let i=0;
  for(const y of high.slots)for(const x of low.slots)
    values[y*Number(low.size)+x]=table[i++];
  const digit=(axis,c,s)=>'(uint32_t(uint32_t('+axis.input.id+') * '+c+'u) >> '+s+')';
  const index=digit(axes[0],low.c,low.shift)+' + ('+
    digit(axes[1],high.c,high.shift+low.shift-32n)+' & '+((high.size-1n)*low.size)+'u)';
  return {values,index};
}
module.exports=function recurrence(fn,env,emit,lit,columns=false){
  const loop=fn.body.at(-2),ret=fn.body.at(-1);
  const countdown=loop?.k==='while';
  if(fn.service||fn.fields||fn.maybe||fn.externalIO||!plain(fn)||fn.type!=='int'||
     fn.params.some(p=>p.type!=='int'||!plain(p))||
     ret?.k!=='return'||!plain(ret))return false;
  if(countdown&&(!plain(loop)||loop.e.k!=='binary'||loop.e.op!=='>'||
     loop.e.a.k!=='name'||loop.e.b.k!=='num'||loop.e.b.v!==0n))return false;
  if(!countdown&&(fn.body.length<3||!fn.body.some(s=>s.k==='set'||s.k==='if')))return false;
  try{
    const axes=[],done=Symbol('early return');
    let cells=1n,nodes=0,answer;
    // Only local slots are in scope. The only external values are literal remainders
    // of nonnegative parameters.
    function expr(e,scope){
      nodes++;
      need(plain(e));
      if(e.k==='num'){const n=word(e.v);return ()=>n}
      if(e.k==='name'){const slot=scope.get(e.name);need(slot);return ()=>slot.value}
      if(e.k==='logic'){
        need(e.op==='and'||e.op==='or');
        const left=expr(e.a,scope),right=expr(e.b,scope);
        return ()=>{const a=left();return (a===0n)===(e.op==='and')?a:right()};
      }
      need(e.k==='binary'&&['+','-','*','/','%','==','!=','<','<=','>','>='].includes(e.op));
      if(e.op==='%'&&e.a.k==='name'&&!scope.has(e.a.name)&&e.b.k==='num'){
        const v=env.get(e.a.name),m=word(e.b.v);
        need(plain(e.a)&&plain(e.b)&&v&&v.lo>=0n&&v.hi<=MAX&&m>=2n&&m<=1024n);
        // One shared period represents every remainder of this argument.
        // The least common multiple divides the product of separate axes.
        let axis=axes.find(a=>a.input===v);
        if(!axis){
          axis={input:v,mod:1n,residue:0n};
          axes.push(axis);
        }
        let x=axis.mod,y=m;
        while(y){const t=x%y;x=y;y=t}
        const factor=m/x;
        axis.mod*=factor;
        cells*=factor;
        // Keep the loop budget unchanged. Straight-line expressions can
        // fill more entries when the results fit in one or two bytes.
        need(cells<=(countdown?1024n:8192n));
        return ()=>axis.residue%m;
      }
      const left=expr(e.a,scope),right=expr(e.b,scope);
      return ()=>binary(e.op,left(),right());
    }
    // Resolve names once, including both arms even for a constant condition.
    // Each declaration overwrites its slot on every entry to its block.
    function block(stmts,scope){
      const ops=stmts.map(s=>{
        need(plain(s)&&['if','var','let','set','return'].includes(s.k));
        const read=expr(s.e,scope);
        if(s.k==='return')return ()=>{answer=store(fn,read());throw done};
        if(s.k==='if'){
          const yes=block(s.yes,new Map(scope)),no=block(s.no,new Map(scope));
          return ()=>read()?yes():no();
        }
        if(s.k==='var'||s.k==='let'){
          need(s.type==='int'&&!scope.has(s.name)&&!env.has(s.name));
          scope.set(s.name,{decl:s});
        }else need(s.k==='set'&&scope.get(s.name)?.decl.k==='var');
        const slot=scope.get(s.name);
        return ()=>{slot.value=store(slot.decl,read())};
      });
      return ()=>{for(const op of ops)op()};
    }
    const scope=new Map(),start=block(fn.body.slice(0,countdown?-2:-1),scope);
    const result=expr(ret.e,scope),outside=nodes;
    const test=countdown&&expr(loop.e,scope),step=countdown&&block(loop.body,new Map(scope));
    const counter=countdown&&scope.get(loop.e.a.name),table=[];
    need(axes.length&&(!countdown||counter));
    // Bound data size (8 KiB) and work (16M expression nodes). Every trip
    // must actually decrease the counter by one, even across branches.
    let budget=1<<24;
    for(let row=0n;row<cells;row++){
      let q=row;
      for(const a of axes){a.residue=q%a.mod;q/=a.mod}
      budget-=nodes;
      need(budget>=0);
      try{
        start();
        if(countdown){
          need(counter.value<=1024n);
          while(test()){
            const before=counter.value;
            budget-=nodes-outside;
            need(budget>=0);
            step();
            need(counter.value===before-1n);
          }
        }
        answer=store(fn,result());
      }catch(e){if(e!==done)throw e}
      table.push(answer);
    }
    if(columns&&axes.length===1&&!countdown&&require('./columnfold')(axes[0].input,axes[0].mod,table,emit))return true;
    if(columns&&axes.length===2&&!countdown&&require('./columnfold').rows(axes,table,bucketAxis,emit))return true;
    // The first axis is the fastest-varying digit, just as above.
    let stride=1n;
    const index=axes.map(({input,mod})=>{
      const cast=input.hi<=4294967295n?'uint32_t':'uint64_t';
      const term='('+cast+'('+input.id+') % '+mod+'u)';
      const out=stride===1n?term:term+' * '+stride+'u';
      stride*=mod;
      return out;
    }).join(' + ');
    const unsigned=table.every(x=>x>=0n);
    const width=[8,16,32,64].find(w=>{
      const end=1n<<BigInt(unsigned?w:w-1);
      return table.every(x=>x>=-end&&x<end);
    });
    need(table.length*width<=8192*8);
    const type=(unsigned?'u':'')+'int'+width+'_t';
    const packed=(experimental.buckets||(!countdown&&(width===8||width===16&&axes.length===1)))?bucketTable(axes,table,width):null;
    emit('static constexpr '+type+' recurrenceTable[] = {'+(packed?.values??table).map(x=>width<=16?String(x):lit(x)).join(',')+'};');
    emit('const int64_t foldResult = recurrenceTable['+(packed?.index??index)+'];');
    return true;
  }catch(e){
    if(e===skip)return false;
    throw e;
  }
};
