'use strict';
// A range loop with a single update of an unrestricted integer. Each
// term is a nonnegative polynomial in the index and local array reads.
// Check all bounds before emitting anything. A miss keeps the usual loop.
const storage=require('./storage.js');
const max=(1n<<32n)-1n;
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&
  !x.act&&!x.nonzero&&!x.auto&&!x.path;
const ref=(e,name)=>plain(e)&&e.k==='name'&&e.name===name;

module.exports=function fold(s,env,fresh,line,lit,fn){
  if(!plain(s)||s.k!=='for'||s.from||s.start!==0n||s.body.length!==1||
     !Number.isSafeInteger(s.count)||s.count<1||s.count>max||fn.gives)return false;
  const set=s.body[0],e=set.e;
  if(!plain(set)||set.k!=='set'||set.name===s.name||!plain(e)||e.k!=='binary'||
     e.op!=='+'||!ref(e.a,set.name))return false;
  const target=env.get(set.name),d=target?.decl;
  if(!plain(d)||d.k!=='var'||d.type!=='int'||d.declaration!=='int'||d.domain||
     d.floor!=null||d.ceiling!=null||d.low!=null||d.high!=null)return false;

  const n=BigInt(s.count);
  let lanes=1,reads=0;
  function term(x){
    if(!plain(x))return null;
    if(x.k==='num'&&x.v>=0n&&x.v<=max)return {hi:x.v,emit:()=>x.v+'u'};
    if(ref(x,s.name))return {hi:n-1n,emit:j=>row(j)};
    if(x.k==='index'&&ref(x.index,s.name)&&!x.more&&x.name!==s.name){
      const a=env.get(x.name);
      // Local stores are checked against the exact cell domain. Avoid
      // callers supplying a wider pointer and any deferred allocation.
      if(!a?.own||a.owner||a.room||!a.size||a.size.lo<n||a.lo<0n||a.hi>max||
         fn.params.some(p=>p.name===x.name))return null;
      reads++;
      if(a.packed)lanes=Math.max(lanes,a.packed.store.lanes);
      return {hi:a.hi,emit:j=>{
        if(!a.packed)return 'uint32_t('+a.id+'['+row(j)+'])';
        const {store,field}=a.packed;
        if(lanes===1||store.lanes===1||!field.bits)return 'uint32_t('+storage.read(a.packed,row(j),lit)+')';
        // For row index*lanes+j, the quotient by store.lanes advances
        // by a whole number of bytes. The remainder depends only on j.
        const byte=index+' * '+(lanes/store.lanes)+'u + '+Math.floor(j/store.lanes)+'u';
        const shift=(j%store.lanes)*store.width+field.shift;
        return '(((uint32_t('+a.id+'['+byte+']) >> '+shift+') & '+((1<<field.bits)-1)+'u) + '+field.lo+'u)';
      }};
    }
    if(x.k!=='binary'||(x.op!=='+'&&x.op!=='*'))return null;
    const a=term(x.a),b=term(x.b);
    if(!a||!b)return null;
    const hi=x.op==='+'?a.hi+b.hi:a.hi*b.hi;
    if(hi>max)return null;
    return {hi,emit:i=>'('+a.emit(i)+' '+x.op+' '+b.emit(i)+')'};
  }
  const t=term(e.b);
  if(!t||!reads||t.hi*n>max)return false;

  // Expose constant shifts for adjacent sub-byte rows. All lane counts
  // divide the largest one. Leave partial groups to the ordinary stride.
  if(s.count%lanes)lanes=1;
  const index=fresh();
  const row=j=>lanes===1?index:'('+index+' * '+lanes+'u + '+j+'u)';
  const sum=fresh(),next=fresh();
  line('uint32_t '+sum+' = 0; // bounded storage sum');
  line('for (uint32_t '+index+' = 0; '+index+' < '+s.count/lanes+'u; ++'+index+') {');
  for(let j=0;j<lanes;j++)line('    '+sum+' += '+t.emit(j)+';');
  line('}');
  // Every prefix is between the original and final accumulator, so
  // one overflow check covers every addition to the initial value.
  line('int64_t '+next+';');
  line('if (__builtin_add_overflow('+target.id+', int64_t('+sum+'), &'+next+')) return false;');
  line(target.id+' = '+next+';');
  return true;
};
