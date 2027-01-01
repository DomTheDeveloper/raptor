'use strict';
// This pass consumes the admitted graph, after record expansion. Unknown
// forms leave native lowering to the ordinary backend.
const decline=Symbol('legacy'), need=x=>{if(!x)throw decline};
const L=-(1n<<63n),H=(1n<<63n)-1n,word=[L,H];
const min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
function lit(x){
 need(typeof x==='bigint'&&x>=L&&x<=H);
 return x===L?'(-9223372036854775807L-1L)':x<0?'('+x+'L)':x+'L';
}
function bounds(p){
 const [a,b]=p.domain||word;
 const d=[max(a,p.floor??L),min(b,p.ceiling??H)];
 need(!p.nonzero&&d[0]>=L&&d[1]<=H&&d[0]<=d[1]);
 return d;
}
function range(o,[a,b],[c,d]){
 let v;
 if(o==='+')v=[a+c,b+d];
 if(o==='-')v=[a-d,b-c];
 if(o==='*'){const t=[a*c,a*d,b*c,b*d];v=[t.reduce(min),t.reduce(max)]}
 if(o==='/'&&c>0n){const t=[a/c,a/d,b/c,b/d];v=[t.reduce(min),t.reduce(max)]}
 if(o==='%'&&c>0n)v=[max(min(a,0n),1n-d),min(max(b,0n),d-1n)];
 return v&&v[0]>=L&&v[1]<=H?v:null;
}
function infer(f){
 // Fixed-point propagation over all writes. Ambiguous names and cycles
 // without a declared bound deliberately stay at machine width.
 const names=new Map(),duplicate=new Set(),writes=new Map(),decl=new Map();
 function def(n,d){if(names.has(n))duplicate.add(n);names.set(n,d)}
 function add(n,e){if(!writes.has(n))writes.set(n,[]);writes.get(n).push(e)}
 for(const p of f.params)def(p.name,bounds(p));
 function scan(body){
  for(const s of body){
   if(['let','var','array'].includes(s.k)){
    const q=s.k==='array'?s.cells||{}:s;
    const given=q.domain||q.floor!==undefined||q.ceiling!==undefined;
    def(s.name,given?bounds(q):null);
    if(!given&&!s.counts)decl.set(s.name,s);
    add(s.name,s.e);
   }else if(['set','put'].includes(s.k))add(s.name,s.e);
   else if(s.k==='for')def(s.name,s.from?null:[BigInt(s.start),BigInt(s.start)+BigInt(s.count)-1n]);
   for(const b of [s.body,s.yes,s.no])if(b)scan(b);
  }
 }
 scan(f.body);
 function val(e){
  if(e?.k==='num')return [e.v,e.v];
  if(e?.k==='name')return !duplicate.has(e.name)&&names.get(e.name);
  if(e?.k==='binary'){const a=val(e.a),b=val(e.b);return a&&b&&range(e.op,a,b)}
  return null;
 }
 const result=new Map();
 for(let k=0;k<4;k++)for(const [n,s] of decl){
  if(names.get(n)||duplicate.has(n))continue;
  const ds=writes.get(n).map(val);
  if(ds.every(d=>d&&d[0]<=d[1]&&d[0]>=L&&d[1]<=H)){
   const d=[ds.map(x=>x[0]).reduce(min),ds.map(x=>x[1]).reduce(max)];
   names.set(n,d);result.set(s,d);
  }
 }
 return result;
}
module.exports=function lower(program,mode){
 try{
 let seq=0,arrays=0;
 const code=[],groups=[],fused=[],defs=new Map(),regs=[];
 const fresh=()=>'p'+seq++,emit=x=>code.push(x);
 const local=(x,d=word)=>{const id=fresh();emit('long '+id+'='+x+';');return {id,d}};
 function check(x,d,q=word){
  const t=[];
  if(q[0]<d[0])t.push(x+'<'+lit(d[0]));
  if(q[1]>d[1])t.push(x+'>'+lit(d[1]));
  if(t.length)emit('if('+t.join('||')+')r_stop();');
 }
 for(const f of program){
  need(/^[A-Za-z_][A-Za-z_0-9]*$/.test(f.name)&&!defs.has(f.name)&&f.type==='int'&&
   f.mode==='finite'&&!f.unit&&!f.maybe&&!f.fields&&!f.service&&!f.effectContract&&
   !f.requires?.length&&!f.when&&!f.assertions?.length);
  const learned=infer(f),env=new Map(),params=[];
  for(const p of f.params){
   need(p.type==='int'&&!p.bool);
   const id=fresh();env.set(p.name,{id,d:bounds(p)});params.push('long '+id);
  }
  emit('static inline long fn_'+f.name+'('+(params.join(',')||'void')+'){');
  for(const v of env.values())check(v.id,v.d);
  // Non-unit-stride loads repeatedly pay a shift or a three-byte decode.
  // Keep byte/word addressing on that path in auto mode.
  const indexed=new Set();
  function indices(e){
   if(!e)return;
   if(e.k==='index'&&e.index.k!=='name'&&e.index.k!=='num')indexed.add(e.name);
   for(const a of [e.a,e.b,e.index,...(e.args||[])])if(a)indices(a);
  }
  function uses(b){
   for(const s of b){
    indices(s.e);indices(s.index);
    for(const a of [s.body,s.yes,s.no])if(a)uses(a);
   }
  }
  uses(f.body);
  // Pack a complete affine fill eight lanes at a time. Each store commits
  // one word, in source order. The fill cannot observe earlier writes.
  const fills=new Map();
  function wordFill(body,v){
   const loop=body[body.indexOf(v.s)+1];
   if(v.s.e.k!=='num'||v.s.e.v!==v.d[0]||v.s.exact%8||loop?.k!=='for'||
      loop.from||loop.start!==0n||loop.count!==v.s.exact||loop.body.length!==1||
      loop.name===v.s.name)return false;
   const t=loop.body[0];
   const pure=e=>e.k==='num'||(e.k==='name'&&e.name!==v.s.name)||
     (e.k==='binary'&&pure(e.a)&&pure(e.b));
   if(t.k!=='put'||t.name!==v.s.name||t.index?.k!=='name'||
      t.index.name!==loop.name||t.index.top||t.at?.top||t.rc||t.release||!pure(t.e))return false;
   fills.set(loop,v);
   return true;
  }
  function plan(body){
   const by=new Map(),stores=new Map(),hot=new Set();
   function visit(b,loop){
    for(const s of b){
     if(loop&&s.k==='set')hot.add(s.name);
     if(s.body)visit(s.body,true);
     if(s.yes){visit(s.yes,loop);visit(s.no,loop)}
    }
   }
   visit(body,false);
   for(const s of body){
    if(!['var','let','array'].includes(s.k))continue;
    const arr=s.k==='array',q=arr?s.cells||{}:s;
    need(!s.blank&&!s.view&&!s.grows&&!q.nonzero&&!q.bool);
    if(arr)need(Number.isInteger(s.exact)&&s.exact>=1&&s.exact<=1000000&&s.type==='int['+s.exact+']');
    else need(s.type==='int');
    const d=learned.get(s)||bounds(q);
    const bits=d[0]===d[1]?0:(d[1]-d[0]).toString(2).length;
    const v={s,d,bits,arr};stores.set(s,v);
    if(!arr&&(mode==='word'||s.name.startsWith('$')||s.counts||bits===64||
      (mode==='auto'&&hot.has(s.name)||s.k==='let'&&learned.has(s)))){
     v.id=fresh();
     if(!s.name.startsWith('$'))regs.push(s.name);
     continue;
    }
    const key=mode==='word'||bits===64?fresh():arr?'A'+(s.packedField?.group||s.name):
      s.name.includes('.')?'O'+s.name.split('.')[0]:'S';
    if(!by.has(key))by.set(key,[]);
    by.get(key).push(v);
   }
   for(const [key,items] of by){
    const bins=[];
    for(const v of items){
     let g=bins.find(x=>mode==='dense'||x.bits+v.bits<=64);
     if(!g){g={id:fresh(),bits:0,arr:v.arr,n:v.s.exact||1,fields:[]};bins.push(g)}
     need(g.n===(v.s.exact||1));v.g=g;v.shift=g.bits;
     g.bits+=mode==='word'?64:v.bits;g.fields.push(v);
    }
    for(const g of bins){
     const b=g.bits,many=g.fields.length>1;
     const widths=g.arr?[0,1,2,4,8,16,24,32,64]:[0,8,16,32,64];
     let fast=widths.find(x=>x>=b);
     const indirect=mode==='auto'&&g.arr&&g.fields.some(t=>indexed.has(t.s.name));
     g.lanes=indirect&&!many&&b===4&&wordFill(body,g.fields[0]);
     if(indirect&&!g.lanes&&b>0&&fast<8)fast=8;
     if(indirect&&fast===24)fast=32;
     g.dense=mode==='dense'&&(fast===undefined||(g.arr?fast>b:Math.ceil(b/8)<fast/8));
     const w=g.w=g.dense?b:fast;
     g.triple=w===24&&!g.dense;
     g.word=mode==='word'||b===64&&!many;
     const size=Math.ceil(g.n*w/8);
     if(g.arr){arrays+=size;need(arrays<=4194304)}
     groups.push({function:f.name,kind:g.arr?(items[0].s.packedField?'object array':'array'):key[0]==='O'?'object':'variables',
      length:g.n,bits:b,stride:w,bytes:size,indexed:indirect,lanesPerWord:g.lanes?8:undefined,fields:g.fields.map(t=>({name:t.s.name,lo:String(t.d[0]),hi:String(t.d[1]),bits:t.bits,shift:t.shift,inferred:learned.has(t.s)}))});
     if(!w)continue;
     const raw=g.dense||g.triple||w<8;
     const type=g.lanes?'unsigned int':g.word?'long':raw||w===8?'unsigned char':w===16?'unsigned short':w===32?'unsigned int':'unsigned long';
     const n=g.lanes?g.n/8:raw?size:g.n;
     emit(type+' '+g.id+((g.arr||g.dense)?'['+n+']'+(many||w<8||g.dense?'={0}':''):'=0')+';');
    }
   }
   return stores;
  }
  function access(v,i,x){
   const {g,d,bits:b,shift}=v;
   if(!g)return x?emit(v.id+'='+x+';'):{id:v.id,d};
   if(g.word){
    const place=g.id+'['+i+']';return x?emit(place+'='+x+';'):local(place,d);
   }
   if(!b)return x?undefined:{id:lit(d[0]),d};
   const encoded=x?'((unsigned long)'+x+'-(unsigned long)'+lit(d[0])+')':'';
   const unpack=y=>local('(long)((__int128)('+y+')+(__int128)'+lit(d[0])+')',d);
   if(g.lanes){
    const ix='((unsigned)('+i+'))', off='(('+ix+'%8)*4)';
    const place=g.id+'['+ix+'/8]';
    if(x)return emit(place+'=('+place+'&~(15u<<'+off+'))|((unsigned)'+encoded+'<<'+off+');');
    return unpack('((' +place+'>>'+off+')&15u)');
   }
   if(g.dense){
    const bit='('+i+'*'+g.w+'L+'+shift+'L)';
    return x?emit('rp_put('+g.id+','+bit+','+b+','+encoded+');'):
     unpack('rp_get('+g.id+','+bit+','+b+')');
   }
   const lanes=g.w<8?8/g.w:1;
   const pos=lanes===1?i:'('+i+'/'+lanes+')';
   const off=lanes===1?String(shift):'('+shift+'+('+i+'%'+lanes+')*'+g.w+')';
   const place=g.id+(g.arr?'['+pos+']':'');
   const ptr=g.id+'+3*'+i;
   let old='((unsigned long)'+place+')';
   if(g.triple){
    old=fresh();emit('unsigned long '+old+'=0;');
    if(!x||g.fields.length!==1){
     const h=fresh();emit('unsigned short '+h+';__builtin_memcpy(&'+h+','+ptr+',2);');
     emit(old+'='+h+'|((unsigned long)'+g.id+'[3*'+i+'+2]<<16);');
    }
   }
   const mask=((1n<<BigInt(b))-1n)+'UL';
   if(!x)return unpack(g.fields.length===1&&lanes===1?old:'(('+old+'>>'+off+')&'+mask+')');
   const merge=g.fields.length===1&&lanes===1?encoded:'(('+old+'&~('+mask+'<<'+off+'))|('+encoded+'<<'+off+'))';
   if(g.triple)emit(old+'='+merge+';__builtin_memcpy('+ptr+',&'+old+',2);'+g.id+'[3*'+i+'+2]='+old+'>>16;');
   else emit(place+'='+merge+';');
  }
  // A fresh zero accumulator and bounded prefixes permit reassociation.
  function reduce(s,init,scope){
   if(init?.k!=='var'||init.e?.k!=='num'||init.e.v!==0n||
      s.start!==0n||s.from||s.body.length!==1||s.count<1)return false;
   const t=s.body[0],e=t.e,a=scope.get(init.name);
   if(t.k!=='set'||t.name!==init.name||t.name===s.name||e?.k!=='binary'||
      e.op!=='+'||e.a.k!=='name'||e.a.name!==t.name||e.b.k!=='index'||e.b.top||
      e.b.index.k!=='name'||e.b.index.name!==s.name||!a?.id||a.g||a.d[0]!==L||a.d[1]!==H)return false;
   const v=scope.get(e.b.name),g=v?.g;
   if(!g?.arr||g.fields.length!==1||g.word||g.lanes||g.dense||!g.w||g.w>32||s.count>g.n)return false;
   const n=BigInt(s.count),lo=v.d[0],hi=v.d[1];
   if(n*lo<L||n*hi>H)return false;
   const raw=fresh(),i=fresh();
   if(g.triple)emit('long '+raw+'=rt_sum_le24('+g.id+','+n+');');
   else if(g.w<8)emit('long '+raw+'=rp_lane_sum('+g.id+','+n+','+g.w+');');
   else emit('long '+raw+'=0;for(long '+i+'=0;'+i+'<'+n+';'+i+'++)'+raw+'+='+g.id+'['+i+'];');
   emit(a.id+'='+raw+'+'+lit(lo*n)+';');
   fused.push({function:f.name,array:e.b.name,op:'sum',length:s.count,width:g.w});
   return true;
  }
  // When a complete local array is consumed exactly once by an adjacent
  // identity-index sum, stream each checked producer value to the accumulator.
  // Only pure, constant-size, non-aliased scratch buffers can be removed.
  function streamReduction(body){
   if(mode!=='auto'||body.length<5)return body;
   const [array,fill,zero,sum,ret]=body.slice(-5);
   if(array.k!=='array'||array.packedField||array.blank||array.rc||array.grows||
      array.view||array.release||array.e?.k!=='num'||array.cells?.nonzero||
      !Number.isSafeInteger(array.exact)||array.exact<1||array.exact>1000000||
      array.type!=='int['+array.exact+']')return body;
   const d=learned.get(array)||bounds(array.cells||{});
   if(array.e.v<d[0]||array.e.v>d[1])return body;
   if([fill,sum].some(s=>s.k!=='for'||s.from||s.start!==0n||
         s.count!==array.exact||s.name===array.name||s.name===zero.name))return body;
   const t=sum.body[0],e=t?.e;
   if(zero.k!=='var'||zero.e?.k!=='num'||zero.e.v!==0n||zero.domain||zero.nonzero||
      zero.type!=='int'||zero.name===array.name||
      sum.body.length!==1||t.k!=='set'||t.name!==zero.name||
      e?.k!=='binary'||e.op!=='+'||e.a.k!=='name'||e.a.name!==zero.name||
      e.b.k!=='index'||e.b.top||e.b.name!==array.name||e.b.index.k!=='name'||
      e.b.index.name!==sum.name||ret.k!=='return'||ret.e?.k!=='name'||ret.e.name!==zero.name)return body;
   const store=fill.body.at(-1);
   if(store?.k!=='put'||store.name!==array.name||store.index?.k!=='name'||
      store.index.name!==fill.name||store.at?.top||store.rc||store.release||
      fill.body.slice(0,-1).some(s=>s.k!=='let'||s.name===zero.name||s.name===array.name))return body;
   const independent=x=>x.k==='num'||(x.k==='name'&&x.name!==array.name&&x.name!==zero.name)||
      (x.k==='binary'&&independent(x.a)&&independent(x.b));
   if(!fill.body.every(s=>independent(s.e)))return body;
   const count=BigInt(array.exact);
   if(d[0]*count<L||d[1]*count>H)return body;
   const field={k:'let',type:'int',name:'$rp_stream',domain:d,e:store.e};
   const update={...t,e:{...e,b:{k:'name',name:field.name}}};
   const loop={...fill,body:[...fill.body.slice(0,-1),field,update]};
   fused.push({function:f.name,array:array.name,op:'streamed checked sum',length:array.exact,
    bits:d[1]===d[0]?0:(d[1]-d[0]).toString(2).length,inferred:learned.has(array),bytes:0});
   return [...body.slice(0,-5),zero,loop,ret];
  }

  const safeAdds=new Map();
  // One additive update per iteration. Its RHS is still evaluated with
  // checked arithmetic. Only the final addition can be simplified.
  function induction(loop,init){
   if(init?.k!=='var'||init.e?.k!=='num'||init.e.v!==0n||loop.name===init.name)return;
   const last=loop.body.at(-1),e=last?.e;
   if(last?.k!=='set'||last.name!==init.name||e.k!=='binary'||e.op!=='+'||
      e.a.k!=='name'||e.a.name!==init.name)return;
   if(loop.body.slice(0,-1).every(s=>!s.body&&!s.yes&&s.name!==init.name))
     safeAdds.set(e,BigInt(loop.count));
  }
  function block(body,parent){
   const scope=new Map(parent),stores=plan(body),values=new Map();
   function index(v,e){
    need(v?.arr);const i=expr(e);
    check(i.id,[0n,BigInt(v.g.n)-1n],i.d);return i.id;
   }
   function expr(e){
    need(e&&!e.top&&!e.within);
    if(e.k==='num')return {id:lit(e.v),d:[e.v,e.v]};
    if(e.k==='name'){const v=scope.get(e.name);need(v&&!v.arr);return values.get(v)||access(v,'0')}
    if(e.k==='index'){const v=scope.get(e.name);return access(v,index(v,e.index))}
    if(e.k==='binary'){
     const o=e.op;
     need(['+','-','*','/','%','<','>','==','!=','<=','>='].includes(o));
     const a=expr(e.a),b=expr(e.b);
     if(o.length>1||o==='<'||o==='>')return local('('+a.id+o+b.id+')',[0n,1n]);
     const q=range(o,a.d,b.d),fn={'+':'r_add','-':'r_sub','*':'r_mul','/':'r_div','%':'r_rem'}[o];
     const n=safeAdds.get(e);
     const proven=n&&b.d[0]*n>=L&&b.d[1]*n<=H;
     const small=q&&q[0]>=0n&&q[1]<=4294967295n&&a.d[0]>=0n&&a.d[1]<=4294967295n&&b.d[0]>=0n&&b.d[1]<=4294967295n;
     const op=small?'((unsigned)'+a.id+o+'(unsigned)'+b.id+')':'('+a.id+o+b.id+')';
     return local(q||proven?op:fn+'('+a.id+','+b.id+')',q||word);
    }
    if(e.k==='call'){
     const callee=defs.get(e.name),args=e.args.map(x=>expr(x).id);
     if(!callee&&['min','max'].includes(e.name)&&args.length===2&&!program.some(g=>g.name===e.name))return local('r_'+e.name+'('+args+')');
     need(callee&&callee.params.length===args.length);
     return local('fn_'+callee.name+'('+args+')',bounds(callee));
    }
    throw decline;
   }
   for(const [pos,s] of body.entries()){
    need(!s.rc&&!s.release);
    if(s.k==='for'){
     need(!s.from&&Number.isSafeInteger(s.count)&&s.count>=0);
     values.clear();
     if(!s.count||reduce(s,body[pos-1],scope))continue;
     if(fills.has(s)){
      const v=fills.get(s),i=fresh(),k=fresh(),z=fresh(),j=fresh();
      need(scope.get(v.s.name)===v);
      emit('for(unsigned '+i+'=0;'+i+'<'+s.count/8+';'+i+'++){unsigned '+z+'=0;');
      emit('#pragma GCC unroll 8');
      emit('for(unsigned '+k+'=0;'+k+'<8;'+k+'++){long '+j+'='+i+'*8+'+k+';');
      const prev=scope.get(s.name);
      scope.set(s.name,{id:j,d:[0n,BigInt(s.count)-1n]});
      const x=expr(s.body[0].e);
      check(x.id,v.d,x.d);
      emit(z+'|=(unsigned)((unsigned long)'+x.id+'-(unsigned long)'+lit(v.d[0])+')<<('+k+'*4);}');
      emit(v.g.id+'['+i+']='+z+';}');
      if(prev)scope.set(s.name,prev);else scope.delete(s.name);
      continue;
     }
     induction(s,body[pos-1]);
     const start=BigInt(s.start),end=start+BigInt(s.count),id=fresh(),inner=new Map(scope);
     inner.set(s.name,{id,d:[start,end-1n]});
     emit('for(long '+id+'='+lit(start)+';'+id+'<'+lit(end)+';'+id+'++){');
     block(s.body,inner);emit('}');continue;
    }
    if(s.k==='while'){values.clear();emit('for(;;){');const x=expr(s.e);emit('if(!'+x.id+')break;');block(s.body,scope);emit('}');continue}
    const a=expr(s.e);
    if(s.k==='if'){values.clear();emit('if('+a.id+'){');block(s.yes,scope);emit('}else{');block(s.no,scope);emit('}');continue}
    if(s.k==='return'){check(a.id,bounds(f),a.d);emit('return '+a.id+';');continue}
    const decl=stores.get(s),v=decl||scope.get(s.name);need(v);
    check(a.id,v.d,a.d);
    if(decl){
     if(v.arr){
      if((v.g.word||v.bits)&&!(!v.g.word&&(v.g.w<8||v.g.fields.length>1||v.g.dense)&&s.e.k==='num'&&s.e.v===v.d[0])){
       const id=fresh();emit('for(long '+id+'=0;'+id+'<'+v.g.n+';'+id+'++){');
       access(v,id,a.id);emit('}');
      }
     }else if(v.g){const snap=local(a.id,v.d);access(v,'0',snap.id);values.set(v,snap)}
     else emit('long '+v.id+'='+a.id+';');
     scope.set(s.name,v);
    }else if(s.k==='put'){need(!s.at?.top);access(v,index(v,s.index),a.id)}
    else if(s.k==='set'){need(!v.arr);if(v.g){const snap=local(a.id,v.d);access(v,'0',snap.id);values.set(v,snap)}else access(v,'0',a.id)}
    else throw decline;
   }
  }
  if(mode==="auto"){const plan=require("./periodsum.js")(f,env,{bounds,range,L,H,lit});if(plan){emit(plan.code+"}");fused.push(plan.note);defs.set(f.name,f);continue}}
  block(streamReduction(f.body),env);emit('r_stop();}');defs.set(f.name,f);
 }
 if(!groups.length&&!fused.length&&mode!=='word')return null;
 const last=program.at(-1);
 emit('int raptor_main(long argc,char**argv){if(argc!='+(last.params.length+1)+')return rt_error(1);');
 last.params.forEach((p,i)=>emit('long arg'+i+';{int e=rt_parse(argv['+(i+1)+'],&arg'+i+');if(e)return rt_error(e);}'));
 emit('return rt_print(fn_'+last.name+'('+last.params.map((_,i)=>'arg'+i).join(',')+'));}');
 return {body:code.join('\n')+'\n',report:{mode,groups,arrays,regs,fused}};
 }catch(e){if(e===decline)return null;throw e}
};


