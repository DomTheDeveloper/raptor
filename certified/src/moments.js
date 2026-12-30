'use strict';
// An ordered pair of modular prefix sums depends on just two independent
// block reductions. The same reductions also suffice for index-weighted sums.
module.exports=function moments(fn,env,emit,cli=false,wide=false){
  const plain=t=>t&&!t.num&&!t.nonzero&&!t.act&&!t.flow&&!t.wraps&&!t.check&&!t.within&&!t.fit;
  if(fn.service||fn.fields||fn.maybe||fn.type!=='int'||fn.externalIO||
     !plain(fn)||fn.body.length!==4||fn.params.length!==1||fn.params[0].type!=='text')return false;
  const [a,b,loop,ret]=fn.body;
  const natural=e=>plain(e)&&e.k==='num'&&e.v>=0n&&e.v<=65536n;
  const variable=s=>plain(s)&&s.k==='var'&&s.type==='int'&&natural(s.e)&&
    (s.declaration==='int'||s.domain);
  if(!variable(a)||!variable(b)||!plain(loop)||loop.k!=='for'||loop.body.length!==2||
     loop.from!==fn.params[0].name||new Set([a.name,b.name,loop.name,loop.from]).size!==4||
     !plain(ret)||ret.k!=='return')return false;
  const input=env.get(loop.from);
  if(input?.type!=='uint8_t'||!input.size)return false;
  const ref=(e,n)=>plain(e)&&e.k==='name'&&e.name===n;
  const op=(e,k)=>plain(e)&&e.k==='binary'&&e.op===k;
  const store=(s,d)=>s.k==='set'&&s.name===d.name&&plain({...s,fit:null})&&
    (!s.fit||d.domain&&Array.isArray(s.fit)&&s.fit.every(t=>!t.check&&
      (t.k==='under'&&t.limit===d.domain[0]||t.k==='over'&&t.limit===d.domain[1])));
  const [one,two]=loop.body;
  if(!store(one,a)||!store(two,b))return false;
  const x=one.e,y=two.e,end=ret.e;
  const n=input.size.id,src=input.id;
  let modulus,scale;
  if(ref(end,a.name)){
    if(a.domain||b.domain||a.e.v!==0n||b.e.v!==1n||
       !op(x,'+')||!ref(x.a,a.name)||!op(x.b,'*')||!ref(x.b.a,b.name)||!ref(x.b.b,loop.name)||
       !op(y,'+')||!ref(y.a,b.name)||!natural(y.b)||y.b.v!==1n)return false;
    // 255*n*(n+1)/2 fits in a signed word through this length.
    // The CLI has an independent 32-bit length cap. Each block term
    // still fits signed 64 bits. Only the sum of all blocks needs widening.
    if(wide){
      if(!cli||fn.domain||a.declaration!=='int'||b.declaration!=='int')return false;
      emit('unsigned __int128 foldResult = 0;');
    }else{
      emit('if ('+n+' < 0 || '+n+' > 268435455) return false;');
      emit('int64_t foldResult = 0;');
    }
  }else{
    if(wide)return false;
    const update=(e,d,v)=>op(e,'%')&&natural(e.b)&&op(e.a,'+')&&
      ref(e.a.a,d.name)&&ref(e.a.b,v);
    if(!update(x,a,loop.name)||!update(y,b,a.name)||x.b.v!==y.b.v||x.b.v<2n||
       !op(end,'+')||!ref(end.b,a.name)||!op(end.a,'*')||
       !natural(end.a.a)||!ref(end.a.b,b.name))return false;
    modulus=x.b.v;
    scale=end.a.a.v;
    if([a,b].some(d=>d.e.v>=modulus||d.domain&&(d.domain[0]>0n||d.domain[1]<modulus-1n)))return false;
    if(!cli)emit('if ('+n+' < 0) return false;');
    emit('uint32_t first = '+a.e.v+'u, second = '+b.e.v+'u;');
  }
  // A 4096-byte block contributes at most 2,139,617,280 to either
  // weighted sum. Even after adding (4096+1)*65535 this fits uint32_t.
  emit('int64_t base = 0;');
  if(!modulus)require('./dot')(emit,src,n,'base',true);
  emit('for (; base < '+n+';) {');
  emit('    const uint32_t len = '+n+' - base > 4096 ? 4096u : uint32_t('+n+' - base);');
  emit('    uint32_t sum = 0, weighted = 0;');
  emit('    for (uint32_t j = 0; j < len; ++j) {');
  emit('        const uint32_t byte = '+src+'[base+j];');
  emit('        sum += byte;');
  emit('        weighted += byte * '+(modulus?'(len-j)':'(j+1u)')+';');
  emit('    }');
  if(modulus){
    emit('    second = (second + len*first + weighted) % '+modulus+'u;');
    emit('    first = (first + sum) % '+modulus+'u;');
  }else emit('    foldResult += base * sum + weighted;');
  emit('    base += len;');
  emit('}');
  if(modulus)emit('const int64_t foldResult = int64_t(second)*'+scale+' + first;');
  return true;
};
