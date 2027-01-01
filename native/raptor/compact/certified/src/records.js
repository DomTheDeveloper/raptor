/* Records. Most records become separate integer fields, so p.x is an ordinary
   variable named "p.x". Copied locals with unconstrained fields use a private
   array instead. Its ordinary checked copy loop is eligible for Perceus.
   A function returning a record carries one value per field, named by unpack. */
const Records=(()=>{
'use strict';
const limit=32;
function lower(fns,fail,part=false){   // part: only a function and what it calls
 const records=fns.records;
 if(!records.size&&!fns.fields)return;
 const mismatch=(line,why)=>fail('TypeMismatch',line,why);
 // Integer fields in order, with nested records spelled out as a.b.
 const flat=new Map(),layouts=new Map();
 const layout=typeof module!=='undefined'&&module.exports?require('./layout.js'):null;
 function plan(name){
  if(!layout)return null;
  if(!layouts.has(name)){
   try{layouts.set(name,layout(records,name))}
   catch(e){if(!e.diagnostic)throw e;layouts.set(name,null)}
  }
  return layouts.get(name);
 }
 for(const [name,r] of records){
  const out=[];
  for(const f of r.fields){
   if(f.record)for(const g of flat.get(f.record))out.push({...g,name:f.name+'.'+g.name});
   else out.push(f);
  }
  if(out.length>limit)fail('Budget',r.line,'A record holds at most '+limit+' integers.');
  flat.set(name,out);
 }
 // Literal text is a closed set. Intern it once for the program, keeping its
 // length in the low bits. Only text values can carry these codes, never an
 // integer expression or an unchecked input. The lexer caps tokens at 64 bytes.
 const texts=new Map(),radix=64n,seen=new WeakSet();
 const num=(v,line)=>({k:'num',v:BigInt(v),line});
 const collect=x=>{
  if(!x||typeof x!=='object'||seen.has(x))return;
  seen.add(x);
  if(x.k==='literalText'&&!texts.has(x.value))texts.set(x.value,BigInt(texts.size)*radix+BigInt(x.value.length));
  for(const v of Object.values(x))collect(v);
 };
 for(const f of fns)collect(f.body);
 const isText=f=>f?.type==='text';
 const own=x=>({type:'int',domain:x.domain,nonzero:x.nonzero,declaration:isText(x)?'int':x.declaration});
 const number=(v,line)=>{
  if(v.text)mismatch(line,'Use text with len, print, == or !=, or store it in a text field.');
  return v;
 };
 const held=f=>f.domain?{cells:{domain:f.domain,declaration:f.declaration}}:{};
 const sigs=new Map(fns.map(f=>[f.name,{params:f.params.map(p=>({...p})),record:f.record}]));
 for(const f of fns)if(records.has(f.name))fail('Duplicate',f.line,'A record already has this name.');
 const plainArray=(name,line)=>{
  if(flat.get(name).some(f=>f.nonzero&&!f.domain))
   fail('Unsupported',line,'An array element cannot be a nonzero int. Give the field of '+name+' a range, such as int[1..100].');
 };
 const any=(e,test)=>!!e&&(test(e)||any(e.a,test)||any(e.b,test)||any(e.index,test)||!!e.args?.some(x=>any(x,test)));
 const copy=e=>{
  const o={...e};
  for(const k of ['a','b','index'])if(e[k])o[k]=copy(e[k]);
  if(e.args)o.args=e.args.map(copy);
  return o;
 };
 const isCall=e=>e.k==='call',userCall=e=>isCall(e)&&sigs.has(e.name);
 const makes=e=>isCall(e)&&(records.has(e.name)||!!sigs.get(e.name)?.record);
 // Only these calls can move or repeat without anyone noticing.
 const quiet=new Set(['len','min','max','bits','sbits']);
 const acts=e=>any(e,x=>isCall(x)&&!quiet.has(x.name)&&!records.has(x.name));
 const shuffled=e=>isCall(e)&&records.has(e.name)&&!!e.names&&acts(e);
 // Does this block always return?
 const leaves=body=>{
  const s=body.at(-1);
  return !!s&&(s.k==='return'||s.k==='forever'||s.k==='if'&&leaves(s.yes)&&leaves(s.no)||s.k==='match'&&s.arms.every(a=>leaves(a.body)));
 };
 let serial=0;
 for(const fn of fns){
  const last=fn===fns.at(-1)&&!part,exotic=body=>body.some(s=>['cell','store','parallel','lock','ref','borrow','borrow_mut'].includes(s.k)||
   [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].some(b=>b&&exotic(b)));
  const odd=exotic(fn.body);
  // Keep scalar range information for refined fields, and dotted names where
  // a loop invariant or a decreases clause refers to them directly.
  const copied=new Set(fn.body.filter(s=>['var','let'].includes(s.k)&&s.e.k==='name').map(s=>s.e.name));
  const index=(name,i,line)=>({k:'index',name,index:num(i,line),line});
  const put=(name,i,e,line)=>({k:'put',line,name,index:num(i,line),at:index(name,i,line),e});
  function pack(record,parts,from,out,line){
   const name='$object'+serial++,exact=parts.length;
   out.push({k:'array',line,name,object:record,exact,type:'int['+exact+']',declaration:'int[='+exact+']',blank:true,e:num(0,line)});
   if(from){
    const at='$slot'+serial++,id=()=>({k:'name',name:at,line});
    out.push({k:'for',line,name:at,start:0n,count:exact,body:[{
     k:'put',line,name,index:id(),at:{k:'index',line,name,index:id()},e:{k:'index',line,name:from,index:id()}
    }]});
   }else parts.forEach((e,i)=>out.push(put(name,i,e,line)));
   return name;
  }
  if(fn.record){
   if(fn.maybe)fail('Unsupported',fn.line,'A Result carries one integer.');
   if(last)mismatch(fn.line,'The last function is the entry point and returns an integer. Return one field.');
   if(fn.claim==='nohalt')fail('Unsupported',fn.line,'A nohalt function has no result. Omit its return annotation.');
  }
  const env=new Map(),params=[],lengths=[];
  const declare=(env,name,t,line)=>{
   if(env.has(name))fail('Duplicate',line,'Name already in use.');
   env.set(name,t);
  };
  for(const p of fn.params){
   declare(env,p.name,{record:p.record,array:!!p.record&&p.type.endsWith(']')},fn.line);
   if(!p.record){params.push(p);continue}
   const array=p.type.endsWith(']'),fields=flat.get(p.record);
   if(fn===fns.at(-1)&&fields.some(isText))fail('Unsupported',fn.line,'An object with literal text cannot be a program input.');
   if(array)plainArray(p.record,fn.line);
   const suffix=array?p.declaration.slice(p.record.length):'';
   for(const f of fields)params.push(array?{name:p.name+'.'+f.name,type:'int'+suffix.replace('=',''),exact:p.exact,...held(f),declaration:(f.domain?f.declaration:'int')+suffix}:{...own(f),name:p.name+'.'+f.name});
   // The columns of one array of records share a length.
   if(array&&!p.exact)for(const f of fields.slice(1)){
    const len=n=>({k:'call',name:'len',line:fn.line,args:[{k:'name',name:p.name+'.'+n,line:fn.line}]});
    lengths.push({k:'require',line:fn.line,e:{k:'binary',op:'==',line:fn.line,a:len(fields[0].name),b:len(f.name)}});
   }
  }
  if(params.length>limit)fail('Budget',fn.line,'The arguments hold more than '+limit+' values.');
  /* Lower one expression. An integer gives {e}. A record gives {record,parts}.
     pre collects statements to run first, or is null where nothing can. */
  function lift(e,env,pre,all){
   const go=x=>lift(x,env,pre,all),{k,line}=e;
   const int=x=>{
    const v=number(go(x),line);
    if(v.record)mismatch(line,'Expected an integer, found '+v.record+(v.array?' array.':'.'));
    return v.e;
   };
   const early=()=>{if(!pre)fail('Unsupported',line,'Store this record with let before the test.')};
   // Give a fresh record a name, checking its declared ranges.
   const settle=v=>{
    // Sums of known values cannot fail or act, so they need no name of their own.
    if(!v.fresh||!flat.get(v.record).some(f=>f.domain||f.nonzero)&&
     !v.parts.some(e=>any(e,x=>!['num','name'].includes(x.k)&&!(x.k==='binary'&&'+-*'.includes(x.op)))))return v;
    early();
    const base='$r'+serial++;
    flat.get(v.record).forEach((f,i)=>pre.push({k:'let',line,name:base+'.'+f.name,...own(f),e:v.parts[i]}));
    return {record:v.record,parts:flat.get(v.record).map(f=>({k:'name',name:base+'.'+f.name,line}))};
   };
   if(k==='literalText')return {text:true,e:num(texts.get(e.value),line)};
   if(k==='num')return {e:{...e}};
   if(k==='name'){
    const t=env.get(e.name);
    if(t?.literal)return {text:true,e:{k:'name',name:t.literal,line}};
    if(!t?.record)return {e:{...e}};
    if(t.array)return {record:t.record,array:e.name};
    if(t.packed)return {record:t.record,packed:t.packed,parts:flat.get(t.record).map((_,i)=>index(t.packed,i,line))};
    return {record:t.record,parts:flat.get(t.record).map(f=>({k:'name',name:e.name+'.'+f.name,line}))};
   }
   if(k==='index'){
    const t=env.get(e.name),index=int(e.index);
    if(!t?.record)return {e:{...e,index}};
    if(!t.array)mismatch(line,e.name+' is one '+t.record+', not an array.');
    // Calls were moved out where they can be. Elsewhere they would run once per field.
    if(acts(index))early();
    return {record:t.record,parts:flat.get(t.record).map(f=>({k:'index',name:e.name+'.'+f.name,index:copy(index),line}))};
   }
   if(k==='field'){
    const v=go(e.a);
    if(!v.record||v.array)mismatch(line,'Only a record has fields.');
    return select(settle(v),e.name,line);
   }
   if(k==='call'){
    if(records.has(e.name)){
     const fields=records.get(e.name).fields,names=e.names||[],args=fields.map(()=>null);
     if(shuffled(e))early();
     if(e.args.length!==fields.length)fail('Arity',line,e.name+' has '+fields.length+' field'+(fields.length>1?'s':'')+': '+fields.map(f=>f.name).join(', ')+'.');
     // Read in written order, then place by name.
     const parts=[];
     e.args.forEach((x,i)=>{
      const at=names[i]===undefined?i:fields.findIndex(f=>f.name===names[i]);
      if(at<0)fail('Name',line,e.name+' has no field '+names[i]+'.');
      if(args[at])fail('Duplicate',line,'Field '+fields[at].name+' is given twice.');
      args[at]=go(x);
      if(!!args[at].text!==isText(fields[at]))
       mismatch(line,'Field '+fields[at].name+' needs '+(isText(fields[at])?'literal text':fields[at].record||'an integer')+'.');
      if((args[at].record||null)!==(fields[at].record||null)||args[at].array)
       mismatch(line,'Field '+fields[at].name+' needs '+(fields[at].record||'an integer')+'.');
     });
     for(const a of args)parts.push(...(a.record?a.parts:[a.e]));
     return {record:e.name,parts,fresh:true};
    }
    if(e.names)fail('Syntax',line,'Only a record constructor takes named values.');
    if(e.name==='error'||e.name==='finite_int')return {e:{...e}};
    const sig=sigs.get(e.name);
    // A codec is a checked expression. A user function with the same
    // spelling retains its usual semantics.
    if(!sig&&['packed','packed_width','from_bits'].includes(e.name)){
     const encode=e.name==='packed',decode=e.name==='from_bits';
     if(e.args.length!==(decode?2:1))fail('Arity',line,'Use packed(value), packed_width(Type) or from_bits(Type, word).');
     const v=encode?go(e.args[0]):null;
     const name=encode?v.record:e.objectType;
     if(!records.has(name)||v?.array)mismatch(line,'Expected one declared object '+(encode?'value.':'type.'));
     const p=plan(name);
     if(!p)fail('Unsupported',line,'Packing '+name+' requires finite, bounded integer fields.');
     if(p.bits>4096)fail('Budget',line,'The packed word exceeds the integer expression budget.');
     if(!encode&&!decode)return {e:num(p.bits,line)};
     const bin=(op,a,b)=>({k:'binary',line,op,a,b}),pow=n=>num(1n<<BigInt(n),line);
     if(encode){
      const parts=settle(v).parts;
      let word=null;
      p.fields.forEach((f,i)=>{
       const offset=f.lo?bin('-',parts[i],num(f.lo,line)):parts[i];
       const term=f.shift?bin('*',offset,pow(f.shift)):offset;
       word=word?bin('+',word,term):term;
      });
      return {e:word};
     }
     // Check every decoded field, even when the caller uses only a subset.
     early();
     const word=int(e.args[1]),key='$word'+serial++;
     pre.push({k:'let',name:key,line,type:'int',declaration:'unsigned '+p.bits+'-bit word',
      domain:[0n,(1n<<BigInt(p.bits))-1n],e:word});
     const parts=p.fields.map(f=>{
      let x={k:'name',name:key,line};
      if(f.shift)x=bin('/',x,pow(f.shift));
      x=f.bits?bin('%',x,pow(f.bits)):num(0,line);
      if(f.lo)x=bin('+',num(f.lo,line),x);
      return x;
     });
     return settle({record:name,parts,fresh:true});
    }
    if(!sig){
     if(all&&!quiet.has(e.name))fail('Unsupported',line,'Store this record with let before the call to '+e.name+'.');
     if(e.name==='len'&&e.args.length===1){
      const v=go(e.args[0]);
      if(v.text)return {e:{k:'binary',op:'%',line,a:v.e,b:num(radix,line)}};
      if(v.array)return {e:{...e,args:[{k:'name',name:v.array+'.'+flat.get(v.record)[0].name,line}]}};
      if(v.record)mismatch(line,'Expected a collection.');
      return {e:{...e,args:[v.e]}};
     }
     const args=e.args.map(x=>{
      const v=number(go(x),line);
      if(v.record)mismatch(line,'Expected an integer, found '+v.record+(v.array?' array.':'.'));
      return v.e;
     });
     return {e:{...e,args}};
    }
    if(sig.params.length!==e.args.length)fail('Arity',line,'Wrong argument count.');
    const args=e.args.flatMap((x,i)=>{
     const p=sig.params[i],v=number(go(x),line),array=!!p.record&&p.type.endsWith(']');
     if((v.record||null)!==(p.record||null)||!!v.array!==array)mismatch(line,'Expected '+p.declaration+' for '+p.name+'.');
     if(array)return flat.get(p.record).map(f=>({k:'name',name:v.array+'.'+f.name,line}));
     return v.record?v.parts:[v.e];
    });
    const call={...e,args};
    if(sig.record){
     early();
     if(odd)fail('Unsupported',line,'Call this in a function without lists or cells.');
     const base='$r'+serial++,names=flat.get(sig.record).map(f=>base+'.'+f.name);
     pre.push({k:'unpack',line,names,e:call});
     return {record:sig.record,parts:names.map(name=>({k:'name',name,line}))};
    }
    if(!all||!pre)return {e:call};
    // Another call moves ahead of this expression. Keep the written order.
    const name='$r'+serial++;pre.push({k:'let',line,name,type:'int',e:call});
    return {e:{k:'name',name,line}};
   }
   if(k==='logic'){
    const a=int(e.a),b=number(lift(e.b,env,null,all),line);
    return {e:{...e,a,b:b.e}};
   }
   if(all&&(k==='prop'||e.op==='??'))fail('Unsupported',line,'Store this record with let before handling the error.');
   if(k==='binary'){
    let a=go(e.a),b=go(e.b);
    if((a.text||b.text)&&!(a.text&&b.text&&['==','!='].includes(e.op)))
     mismatch(line,'Compare text only with text, using == or !=.');
    if(!a.record&&!b.record)return {e:{...e,a:a.e,b:b.e}};
    if(!['==','!='].includes(e.op)||a.record!==b.record||a.array||b.array)
     mismatch(line,'Records of one type can be compared with == and !=. Use their fields for anything else.');
    a=settle(a);b=settle(b);
    return {e:a.parts.map((x,i)=>({k:'binary',op:e.op,line,a:x,b:b.parts[i]}))
     .reduce((x,y)=>({k:'logic',op:e.op==='=='?'and':'or',line,a:x,b:y}))};
   }
   if(k==='prop')return {e:{...e,a:int(e.a)}};
   return {e:copy(e)};
  }
  function select(v,name,line){
   const fields=records.get(v.record).fields,f=fields.find(f=>f.name===name);
   if(!f)fail('Name',line,v.record+' has no field '+name+'.');
   const parts=v.parts.filter((_,i)=>{const n=flat.get(v.record)[i].name;return n===name||n.startsWith(name+'.')});
   return f.record?{record:f.record,parts}:{e:parts[0],text:isText(f)};
  }
  // The integers inside a target such as p, p.a or p.a.x.
  function target(record,path,line){
   let fields=flat.get(record),prefix='';
   for(const name of path){
    const f=record&&records.get(record).fields.find(f=>f.name===name);
    if(!record)mismatch(line,'Only a record has fields.');
    if(!f)fail('Name',line,record+' has no field '+name+'.');
    prefix+=name;record=f.record;
    fields=fields.filter(g=>g.name===prefix||g.name.startsWith(prefix+'.'));prefix+='.';
   }
   return {record,names:fields.map(f=>f.name),text:!record&&isText(fields[0])};
  }
  const value=(e,env,pre)=>{
   const all=any(e,x=>isCall(x)&&!sigs.has(x.name)&&['packed','from_bits'].includes(x.name)||shuffled(x)||x!==e&&makes(x)&&!records.has(x.name)||
    x.k==='field'&&isCall(x.a)||x.k==='binary'&&(makes(x.a)||makes(x.b))||x.k==='index'&&!!env.get(x.name)?.record&&acts(x.index));
   if(!all||!userCall(e)||sigs.get(e.name).record)return lift(e,env,pre,all);
   // The outermost call already runs last.
   const v=lift(e,env,pre,all),end=pre?.at(-1);
   if(end&&v.e.k==='name'&&end.name===v.e.name){pre.pop();return {e:end.e}}
   return v;
  };
  // Calls in the parts run before anything the index needs.
  const place=(s,parts,env,out)=>{
   if(acts(s.index)&&parts.some(acts)){
    const base='$r'+serial++;
    parts=parts.map((e,i)=>{const name=base+'.'+i;out.push({k:'let',line:s.line,name,type:'int',e});return {k:'name',name,line:s.line}});
   }
   return {parts,index:integer(s.index,env,out)};
  };
  const integer=(e,env,pre)=>{
   const v=number(value(e,env,pre),e.line);
   if(v.record)mismatch(e.line,'Expected an integer, found '+v.record+(v.array?' array.':'.')+' Use one of its fields.');
   return v.e;
  };
  const wanted=(v,record,line,text=false)=>{
   if(!!v.text!==text)mismatch(line,text?'Expected literal text.':'Unexpected text value.');
   if(v.array)mismatch(line,'An array cannot be copied. Copy its elements.');
   if((v.record||null)!==(record||null))mismatch(line,'Expected '+(record||'an integer')+', found '+(v.record||'an integer')+'.');
   return v.record?v.parts:[v.e];
  };
  // Every new value is computed before any target changes.
  function together(parts,touched,out,line){
   const clash=parts.slice(1).some((e,i)=>any(e,x=>['name','index'].includes(x.k)&&touched.slice(0,i+1).includes(x.name)));
   if(!clash)return parts;
   const base='$r'+serial++;
   return parts.map((e,i)=>{
    const name=base+'.'+i;out.push({k:'let',line,name,type:'int',e});
    return {k:'name',name,line};
   });
  }
  function block(body,scope){
   const env=new Map(scope),out=[];
   const inner=(body,extra)=>{
    const e=new Map(env);
    if(extra)declare(e,extra[0],extra[1],extra[2]);
    return block(body,e);
   };
   for(const s of body){
    const {k,line}=s;
    if(k==='let'||k==='var'){
     const v=value(s.e,env,out);
     if(v.text){
      if(s.minimum||s.type&&!s.inferred&&!isText(s))mismatch(line,'Expected '+s.declaration+', found text.');
      const name='$text'+serial++;
      declare(env,s.name,{literal:name},line);
      out.push({k,line,name,type:'int',declaration:'int',e:v.e});
      continue;
     }
     if(v.record||s.record){
      if((!s.type||s.inferred)&&v.record)s.record=v.record;
      const parts=wanted(v,s.record,line);
      const t={record:s.record};
      declare(env,s.name,t,line);
      if(body===fn.body&&!fn.hinted&&!fn.decreases&&(v.packed||copied.has(s.name))&&
         flat.get(s.record).every(f=>!f.domain&&!f.nonzero)){
       t.packed=pack(s.record,parts,v.packed,out,line);
       t.mutable=k==='var';
       continue;
      }
      const end=out.at(-1);
      // let p = f(...) names the results directly.
      if(k==='let'&&end?.k==='unpack'&&end.names[0].startsWith('$')&&parts.length===end.names.length&&parts.every((e,i)=>e.name===end.names[i])){end.names=flat.get(s.record).map(f=>s.name+'.'+f.name);continue}
      flat.get(s.record).forEach((f,i)=>out.push({k,line,name:s.name+'.'+f.name,...own(f),e:parts[i]}));
     }else{declare(env,s.name,{},line);out.push({...s,e:v.e})}
    }else if(k==='array'){
     if(!s.record){out.push({...s,e:integer(s.e,env,out)});declare(env,s.name,{},line);continue}
     plainArray(s.record,line);
     const parts=wanted(value(s.e,env,out),s.record,line);
     declare(env,s.name,{record:s.record,array:true},line);
     const packing=plan(s.record);
     flat.get(s.record).forEach((f,i)=>out.push({k,line,name:s.name+'.'+f.name,exact:s.exact,
      ...(packing?{packedField:{group:s.name,plan:packing,index:i}}:{}),type:'int['+s.exact+']',declaration:(f.domain?f.declaration:'int')+'[='+s.exact+']',...held(f),e:parts[i]}));
    }else if(k==='set'){
     const t=env.get(s.name);
     if(t?.literal){
      if(s.path)mismatch(line,'Only a record has fields.');
      const [e]=wanted(value(s.e,env,out),null,line,true);
      out.push({k,line,name:t.literal,e});
      continue;
     }
     if(!t?.record){
      if(s.path)mismatch(line,'Only a record has fields.');
      out.push({...s,e:integer(s.e,env,out)});continue;
     }
     if(t.array)mismatch(line,'Assign to one element, such as '+s.name+'[0].');
     const to=target(t.record,s.path||[],line),names=to.names.map(n=>s.name+'.'+n);
     const parts=together(wanted(value(s.e,env,out),to.record,line,to.text),t.packed?names.map(()=>t.packed):names,out,line);
     if(t.packed){
      if(!t.mutable)fail('Immutable',line,'This binding is read-only.');
      const fields=flat.get(t.record);
      to.names.forEach((n,i)=>out.push(put(t.packed,fields.findIndex(f=>f.name===n),parts[i],line)));
      continue;
     }
     names.forEach((name,i)=>out.push({k:'set',line,name,e:parts[i]}));
    }else if(k==='put'){
     const t=env.get(s.name);
     const raise=(name,index,e)=>({k:'put',line,name,index,at:{k:'index',line,name,index:copy(index)},e});
     if(!t?.record){
      if(s.path)mismatch(line,'Only a record has fields.');
      const {parts:[e],index}=place(s,[integer(s.e,env,out)],env,out);out.push(raise(s.name,index,e));continue;
     }
     if(!t.array)mismatch(line,s.name+' is one '+t.record+', not an array.');
     const to=target(t.record,s.path||[],line),names=to.names.map(n=>s.name+'.'+n);
     let {parts,index}=place(s,together(wanted(value(s.e,env,out),to.record,line,to.text),names,out,line),env,out);
     // The first write must not move the place of the next one.
     if(names.length>1&&any(index,x=>isCall(x)||x.k==='index')){
      const name='$r'+serial++;out.push({k:'let',line,name,type:'int',e:index});index={k:'name',name,line};
     }
     names.forEach((name,i)=>out.push(raise(name,copy(index),parts[i])));
    }else if(k==='return'){
     // A tail call to this same function becomes a loop.
     if(fn.record&&isCall(s.e)&&s.e.name===fn.name){
      const n=out.length,v=value(s.e,env,out),call=out.at(-1);
      if(out.length===n+1&&call.k==='unpack'){out.pop();out.push({k,line,e:call.e});continue}
      wanted(v,fn.record,line);fail('Unbounded',line,'Give a recursive call plain values, or use a while loop.');
     }
     const v=number(value(s.e,env,out),line);
     if(fn.record)out.push({k,line,e:{k:'record',line,args:wanted(v,fn.record,line).map(copy)}});
     else{
      if(v.record)mismatch(line,'This function returns an integer, not '+v.record+'.');
      out.push({...s,e:v.e});
     }
    }else if(k==='print'&&s.e){
     const v=value(s.e,env,out);
     if(v.record)mismatch(line,'Print one field of the record.');
     if(!v.text){out.push({...s,e:v.e});continue}
     // Evaluate once before selecting the corresponding literal.
     const name='$text'+serial++;
     out.push({k:'let',line,name,type:'int',e:v.e});
     for(const [text,code] of texts)out.push({k:'if',line,e:{k:'binary',op:'==',line,a:{k:'name',name,line},b:num(code,line)},yes:[{k:'print',line,text}],no:[]});
    }else if(k==='for'){
     const t=s.from&&env.get(s.from);
     if(!t?.record){out.push({...s,body:inner(s.body,[s.name,{},line])});continue}
     if(!t.array)mismatch(line,s.from+' is one '+t.record+', not an array.');
     const at='$i'+serial++,fields=flat.get(t.record),id=()=>({k:'name',name:at,line}),num=v=>({k:'num',v,line});
     const lets=fields.map(f=>({k:'let',line,name:s.name+'.'+f.name,type:'int',e:{k:'index',line,name:s.from+'.'+f.name,like:s.from+'.'+fields[0].name,index:id()}}));
     const rest=inner(s.body,[s.name,{record:t.record},line]);
     const exact=params.find(p=>p.name===s.from+'.'+fields[0].name)?.exact??t.exact;
     if(exact)out.push({k:'for',line,name:at,start:0n,count:exact,body:[...lets,...rest]});
     else{
      const len={k:'call',name:'len',line,args:[{k:'name',name:s.from+'.'+fields[0].name,line}]};
      out.push({k:'var',type:'int',declaration:'int',line,name:at,e:num(0n)},{k:'while',line,e:{k:'binary',op:'<',a:id(),b:len,line},
       body:[...lets,...rest,...(leaves(rest)?[]:[{k:'set',line,name:at,e:{k:'binary',op:'+',a:id(),b:num(1n),line}}])]});
     }
    }else if(k==='while'){
     const pre=null;out.push({...s,e:integer(s.e,env,pre),body:inner(s.body)});
    }else if(k==='if'){
     const e=integer(s.e,env,out);out.push({...s,e,yes:inner(s.yes),no:s.no.length?inner(s.no):[]});
    }else if(k==='match'){
     const e=integer(s.e,env,out);
     out.push({...s,e,arms:s.arms.map(a=>({...a,body:inner(a.body,a.tag==='Ok'?[a.name,{},a.line]:null)}))});
    }else if(k==='require'||k==='ensure'){
     if(s.sum){out.push(s);continue}
     const seen=new Map(env);if(k==='ensure'&&fn.record)seen.set('result',{record:fn.record});
     const split=e=>e.k==='logic'&&e.op==='and'?[...split(e.a),...split(e.b)]:[e];
     for(const e of split(integer(s.e,seen,null)))out.push({...s,e});
    }else{
     const c={...s};
     if(s.e)c.e=integer(s.e,env,out);
     if(s.index&&typeof s.index==='object')c.index=integer(s.index,env,out);
     if(s.items)c.items=s.items.map(e=>integer(e,env,out));
     if(s.body)c.body=inner(s.body);
     out.push(c);
    }
    if(k==='array'&&s.record)env.get(s.name).exact=s.exact;
   }
   return out;
  }
  const body=block(fn.body,env);
  fn.params=params;fn.body=[...lengths,...body];
  if(fn.record){fn.type='record';fn.fields=flat.get(fn.record).map(f=>isText(f)?{name:f.name,...own(f)}:f)}
 }
}
return {lower};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Records;
