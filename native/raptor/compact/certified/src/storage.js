'use strict';

// Keep array addressing in the ordinary native emitter. Only its private
// storage changes. A field is an unsigned distance from its lower endpoint,
// at the same shift as in layout.js. Round a row up to a power of two so
// no access straddles a machine word. Sub-byte rows share a byte.
function plan(fn,body,cell,saved,slots){
 const packed=new Map(),banned=new Set(fn.params.map(p=>p.name)),locals=new Set();
 if(fn.resources?.groups||fn.gives)return packed;
 banned.add(saved.hand);
 function scan(x){
  if(!x||typeof x!=='object')return;
  if(Array.isArray(x)){x.forEach(scan);return}
  if(x.k==='array'){
   if(locals.has(x.name))banned.add(x.name);
   locals.add(x.name);
  }else if(x.k==='call'&&x.name==='len'&&x.args.length===1&&x.args[0].k==='name')return;
  else if(x.k&&x.k!=='index'&&x.k!=='put')banned.add(x.name);
  if(x.from&&x.k!=='for')banned.add(x.from);
  if(x.view?.from)banned.add(x.view.from);
  if(Array.isArray(x.names))for(const name of x.names)banned.add(name);
  if(Array.isArray(x.release))for(const name of x.release)banned.add(name);
  for(const [key,value] of Object.entries(x))if(key!=='packedField')scan(value);
 }
 scan(body);

 function consider(columns,layout){
  const n=columns[0].exact;
  if(!Number.isSafeInteger(n)||n<1||layout.bits>64)return;
  let original=0n;
  for(const [i,s] of columns.entries()){
   if(banned.has(s.name)||s.exact!==n||s.type!=='int['+n+']'||s.view||s.grows||
      s.rc||s.object||s.grid||!s.cells?.domain)return;
   const c=cell(s),f=layout.fields[i];
   // Wider mathematical domains may already be using the speculative
   // int64 path. Never encode a clipped interval or an unsupported field.
   if(c.lo!==f.lo||c.hi!==f.hi||c.lo!==s.cells.domain[0]||c.hi!==s.cells.domain[1])return;
   original+=c.bytes;
  }
  const width=[1,2,4,8,16,32,64].find(w=>w>=layout.bits);
  const lanes=width<8?8/width:1,bytes=width<8?1:width/8;
  const count=layout.bits?Math.ceil(n/lanes):0;
  if(BigInt(count)*BigInt(bytes)>=BigInt(n)*original)return;
  const store={width,lanes,count,bytes,type:'uint'+(bytes*8)+'_t',initial:[]};
  for(const [i,s] of columns.entries()){
   packed.set(s,{store,field:layout.fields[i],last:i===columns.length-1});
  }
 }

 function block(stmts){
  for(const [i,s] of stmts.entries()){
   for(const children of [s.body,s.yes,s.no])if(Array.isArray(children))block(children);
   if(s.k!=='array'||!s.cells?.domain)continue;
   if(!s.packedField){
    const [lo,hi]=s.cells.domain;
    if(typeof lo!=='bigint'||typeof hi!=='bigint'||hi<lo)continue;
    const bits=lo===hi?0:(hi-lo).toString(2).length;
    consider([s],{bits,fields:[{lo,hi,bits,shift:0}]});
    continue;
   }
   const {index,group,plan}=s.packedField;
   if(index!==0)continue;
   // guarded() may have inserted a scalar initializer before each
   // column. Nothing can observe the partial row during construction.
   const columns=[];
   for(let j=i;j<stmts.length&&columns.length<plan.fields.length;j++){
    const t=stmts[j],tag=t.packedField;
    if(t.k==='let'&&t.name.startsWith('$cell')&&t.of)continue;
    if(t.k!=='array'||tag?.group!==group||tag.index!==columns.length||
       t.name!==group+'.'+plan.fields[columns.length].name)break;
    columns.push(t);
   }
   if(columns.length===plan.fields.length)consider(columns,plan);
  }
 }
 block(body);
 // A reused slot and its original owner must both remain ordinary arrays.
 const owners=new Set([...packed.keys()].map(s=>s.name));
 for(const [s,name] of slots)if(packed.has(s)||owners.has(name))slots.delete(s);
 return packed;
}

const mask=f=>((1n<<BigInt(f.bits))-1n)+'ULL';
function encode(f,value,lit){
 const offset='uint64_t('+value+')'+(f.lo?' - uint64_t('+lit(f.lo)+')':'');
 return '(('+offset+') & '+mask(f)+')';
}

// Evaluate initializers where the checker placed them, then broadcast
// the finished row once. Blank storage also needs defined bits because
// a masked store reads its neighbours in the same word.
function declare(p,value,deep,fresh,line,lit){
 const {field:f,store:s}=p;
 if(!s.id)s.id=fresh();
 if(f.bits)s.initial.push('('+encode(f,value,lit)+' << '+f.shift+')');
 if(p.last&&s.count){
  let init='('+s.initial.join(' | ')+')';
  if(s.lanes>1)init+=' * '+(255/((1<<s.width)-1))+'ULL';
  const fill=s.type+'('+init+')';
  if(!deep&&s.count*s.bytes<=1024){
   line(s.type+' '+s.id+'['+s.count+']; // packed storage');
   line('std::fill_n('+s.id+', '+s.count+', '+fill+');');
  }else{
   line('std::vector<'+s.type+'> '+s.id+'('+s.count+', '+fill+'); // packed storage');
  }
 }
 return s.id;
}

function address(p,index){
 const {field:f,store:s}=p;
 const i='size_t('+index+')',many=s.lanes>1;
 const place=s.id+'['+i+(many?' / '+s.lanes:'')+']';
 const shift=many?'(('+i+' % '+s.lanes+') * '+s.width+' + '+f.shift+')':f.shift;
 return {place,shift};
}
function read(p,index,lit){
 const f=p.field;
 if(!f.bits)return lit(f.lo);
 const {place,shift}=address(p,index);
 const offset='((uint64_t('+place+') >> '+shift+') & '+mask(f)+')';
 // Use a signed wide intermediate even for intervals crossing zero and
 // extending over more than INT64_MAX offsets. The result fits by plan.
 return f.lo?'(__int128('+offset+') + '+lit(f.lo)+')':offset;
}
function write(p,index,value,line,lit){
 const f=p.field;
 if(!f.bits)return;
 const {place,shift}=address(p,index);
 const keep='(uint64_t('+place+') & ~('+mask(f)+' << '+shift+'))';
 line(place+' = '+p.store.type+'('+keep+' | ('+encode(f,value,lit)+' << '+shift+'));');
}

module.exports={plan,declare,read,write};
