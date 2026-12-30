/* Compile-time types. A type value is a concrete type, or a constructor
   plus its already supplied arguments. The only output is a token sequence
   for one checked type slot. No source text or runtime expressions execute. */
const RaptorTypes=(()=>{
'use strict';
function create(options){
 const standard=options.foundation?.load(source=>{
  // Isolate the library's names and budget from those of the importing program.
  const definitions=new Map(),rows=options.readTypes(source);
  const library=scope({...options,known:new Map(),brought:new Map(),consts:new Map()},definitions);
  for(let i=0;i<rows.length;i++){
   const row=rows[i];
   if(row.indent)options.syntax(row.line,'Start type declarations at the left margin.');
   library.declare(row,row.v==='def'?rows[++i]:null);
  }
  return definitions;
 });
 return scope(options,new Map(),standard);
}
function scope({fail,syntax,ident,scalar,Num,known,brought,consts,limits,prec,constantInteger,rejectLengthComparison,prelude},names,standard){
 const builtins=new Map();
 let fuel=limits.tokens*4,output=0;
 const budget=line=>fail('Budget',line,'Type expression exceeds the compiler budget.');
 const mismatch=(line,msg)=>fail('TypeMismatch',line,msg);
 const concrete=(form,tokens,info)=>({kind:'type',form,tokens,...info});
 const constructor=(name,params,invoke)=>({kind:'constructor',name,params,invoke,bound:[]});
 const signed=n=>n<0n?['-',String(-n)]:[String(n)];
 const numeric=t=>t.form==='sized'||t.form==='int';
 function builtin(name,params,invoke){builtins.set(name,constructor(name,params,invoke))}
 builtin('Int',['int','int'],([lo,hi],line)=>{
  if(lo>hi)fail('Range',line,'The interval is empty.');
  return concrete('sized',['int','{',...signed(lo),'..',...signed(hi),'}'],{domain:[lo,hi]});
 });
 // Generated policy markers cannot be spelled in a program.
 const policies=new Map(),prefixPolicies=new Map();
 function addPolicy(policy,standard=false){
  const {name,line,how}=policy;
  if(names.has(name)||builtins.has(name)||known.has(name)||['bool','type','num','number',...Num.hows].includes(name))
   fail('Duplicate',line,'Choose another policy name. '+name+' is already in use.');
  const marker=how||'$policy'+name;
  if(!how)policies.set(marker,policy);
  const f=constructor(name,['concrete'],([t],at)=>{
   if(t.form!=='sized'||t.policy)mismatch(at,name+' takes a bounded integer without a policy.');
   return concrete('sized',[marker,...t.tokens],{policy:true,unbounded:how==='unlim',domain:t.domain});
  });
  (standard?builtins:names).set(name,f);
  if(standard&&how)prefixPolicies.set(how,f);
 }
 for(const policy of prelude)addPolicy(policy,true);
 builtin('Result',['concrete'],([t],line)=>{
  if(!numeric(t)&&!['bool','text','record'].includes(t.form))mismatch(line,'Result needs a single return type.');
  return concrete('result',['Result','[',...t.tokens,']']);
 });
 for(const name of ['Array','Buffer']){
  const fixed=name==='Array';
  builtin(name,['concrete','int'],([item,n],line)=>{
   if(n<1n||n>BigInt(limits.capacity))fail('Budget',line,name+' needs a size from 1 to '+limits.capacity+'.');
   const size=fixed?['[','=',String(n),']']:['[',String(n),']'];
   if(item.form==='array'){
    if(!fixed||!item.fixed||item.grid||!numeric(item.item)&&item.item.form!=='bool')
     mismatch(line,'A grid needs two fixed dimensions and numeric or boolean elements.');
    if(n*item.n>BigInt(limits.capacity))fail('Budget',line,'The grid exceeds '+limits.capacity+' elements.');
    // In Array(Array(T, columns), rows) the outer argument counts rows.
    return concrete('array',[...item.item.tokens,...size,'[','=',String(item.n),']'],{grid:true,fixed,item,n});
   }
   if(!numeric(item)&&!['bool','record','text'].includes(item.form))mismatch(line,name+' needs an element type.');
   return concrete('array',[...item.tokens,...size],{fixed,item,n});
  });
 }
 // Postfix dimensions use the same checks and token forms as the explicit
 // constructors. The first written dimension stays the row count, even
 // when it came from a previously declared alias.
 const array=builtins.get('Array');
 const fixedSuffix=constructor('Array',['concrete','int'],([item,n],line)=>{
  if(item.form==='array'&&item.fixed&&!item.grid)
   return array.invoke([array.invoke([item.item,n],line),item.n],line);
  return array.invoke([item,n],line);
 });
 const openSuffix=constructor('Buffer',['concrete'],([item],line)=>{
  if(!numeric(item)&&item.form!=='bool')mismatch(line,'Use [] with an integer or boolean element type.');
  return concrete('array',[...item.tokens,'[',']'],{fixed:false,item});
 });
 // The library is a fallback. A program may supply its own Byte, for example.
 const inherited=name=>standard?.has(name)&&!known.has(name)&&!brought.has(name)&&!consts.has(name);
 function lookup(name,line){
  if(names.has(name))return names.get(name);
  if(brought.has(name)||scalar.test(name))return concrete('sized',[name],{domain:brought.has(name)?[brought.get(name).lo,brought.get(name).hi]:Num.range(name),unbounded:brought.get(name)?.how==='unlim'});
  if(known.has(name))return concrete('record',[name]);
  if(builtins.has(name))return builtins.get(name);
  if(['int','bool','text','num','number'].includes(name))return concrete(name,[name]);
  const c=consts.get(name);
  if(c&&!c.value)return BigInt(c.text);
  if(prefixPolicies.has(name))return prefixPolicies.get(name);
  if(inherited(name))return standard.get(name);
  fail('UnknownType',line,'Use a type or an integer constant declared earlier. Unknown name '+name+'.');
 }
 function fresh(r){
  const name=r.name();
  if(names.has(name)||builtins.has(name)||known.has(name)||Num.scalar.test(name)||
    ['bool','type','num','number',...Num.hows].includes(name))fail('Duplicate',r.line,'Choose another name. '+name+' already names a type or keyword.');
  return name;
 }
 // This is logical precision. Addressing and padding belong to the target.
 function width(t,line){
  if(t.form==='bool')return 1n;
  if(t.form==='sized'&&t.domain&&!t.unbounded){
   const [lo,hi]=t.domain;
   return hi===lo?0n:BigInt((hi-lo).toString(2).length);
  }
  if(t.form==='array'&&t.fixed)return t.n*width(t.item,line);
  if(t.form==='record'&&typeof module!=='undefined'&&module.exports)
   return BigInt(require('./layout.js')(known,t.tokens[0]).bits);
  mismatch(line,'BitWidth needs a finite type with a fixed layout.');
 }
 // Capture names lexically. A later declaration cannot change a type function.
 function expression(r,slots,min=0,depth=0,postfix=true){
  const {line}=r;
  if(depth>limits.expression)budget(line);
  const sub=(p=0)=>expression(r,slots,p,depth+1);
  const prefix=ident(r.tok[r.pos+1])&&prefixPolicies.get(r.v);
  if(prefix)r.pos++;
  let e;
  if(r.take('(')){e=sub();r.need(')')}
  else if(r.take('-'))e={op:'-',a:{value:0n},b:sub(10)};
  else if(/^\d+$/.test(r.v)){
   if(r.v.length>4096)budget(line);
   e={value:r.literal()};
  }
  else{
   const name=r.v;
   if(!ident(name))syntax(line,'Expected a type or a compile-time integer.');
   r.pos++;
   if(name==='BitWidth'&&!slots.has(name)&&!names.has(name)&&!known.has(name)&&r.take('(')){
    e={width:sub()};r.need(')');
   }else if(name==='int'&&r.take('{')){
    const lo=sub();r.need('..');const hi=sub();r.need('}');
    e={fn:{value:builtins.get('Int')},args:[lo,hi]};
   }else e=slots.has(name)?{slot:slots.get(name)}:{value:lookup(name,line)};
  }
  while(r.take('(')){
   const args=[];
   if(!r.take(')')){
    do{
     if(args.length>=limits.params)budget(line);
     args.push(sub());
    }while(r.take(','));
    r.need(')');
   }
   if(!args.length)syntax(line,'Supply an argument to a type constructor.');
   if(e.value!==undefined)arity(e.value,args.length,line);
   e={fn:e,args};
  }
  if(prefix)e={fn:{value:prefix},args:[e]};
  while(r.v==='['){
   rejectLengthComparison(r.tok[r.pos+1],line);
   if(!postfix)break;
   r.pos++;
   if(r.take(']'))e={fn:{value:openSuffix},args:[e]};
   else{
    const f=r.take('=')?fixedSuffix:builtins.get('Buffer');
    e={fn:{value:f},args:[e,sub()]};
    r.need(']');
   }
  }
  while(['+','-','*','/','%','<<','>>','**'].includes(r.v)&&prec.get(r.v)>=min){
   const op=r.v;r.pos++;
   e={op,a:e,b:sub(prec.get(op)+(op==='**'?0:1))};
  }
  return e;
 }
 function arity(f,count,line){
  if(f.kind!=='constructor')mismatch(line,'Only a type constructor can take arguments.');
  if(f.bound.length+count>f.params.length)fail('Arity',line,'Too many arguments for '+f.name+'.');
 }
 const kind=v=>typeof v==='bigint'?'int':v.kind==='type'?'concrete':'constructor';
 function checkArgument(f,i,got,line){
  const want=f.params[i];
  if(want==='any'||got==='any')return;
  if(want==='int'&&got!=='int'||want==='type'&&got==='int'||want==='concrete'&&['int','constructor'].includes(got))
   mismatch(line,'Argument '+(i+1)+' of '+f.name+' needs '+(want==='int'?'an integer':want==='type'?'a type':'a concrete type')+'.');
 }
 // Check what is known even for unused definitions. A higher-order
 // parameter's arity and the shape of its result are checked on application.
 function infer(e,params,line,depth=0){
  if(depth>limits.expression)budget(line);
  if(e.value!==undefined)return kind(e.value);
  if(e.slot!==undefined)return params[e.slot];
  const visit=x=>infer(x,params,line,depth+1);
  if(e.width){
   if(['constructor','int'].includes(visit(e.width)))mismatch(line,'BitWidth needs a concrete type.');
   return 'int';
  }
  if(e.op){
   if([visit(e.a),visit(e.b)].some(k=>k!=='any'&&k!=='int'))mismatch(line,'Size arithmetic needs integers.');
   return 'int';
  }
  if(['int','concrete'].includes(visit(e.fn)))mismatch(line,'Only a type constructor can take arguments.');
  const f=e.fn.value,args=e.args.map(visit);
  if(!f)return 'type';
  args.forEach((k,i)=>checkArgument(f,f.bound.length+i,k,line));
  if(f.bound.length+args.length<f.params.length)return 'constructor';
  return builtins.has(f.name)?'concrete':'type';
 }
 function evaluate(e,env,line,depth=0){
  if(--fuel<0||depth>limits.expression)budget(line);
  if(e.value!==undefined)return e.value;
  if(e.slot!==undefined)return env[e.slot];
  const visit=x=>evaluate(x,env,line,depth+1);
  if(e.width)return width(visit(e.width),line);
  if(e.op){
   const a=visit(e.a),b=visit(e.b),op=e.op;
   if(typeof a!=='bigint'||typeof b!=='bigint')mismatch(line,'Size arithmetic needs integers.');
   const k=op==='**'?'power':op==='<<'||op==='>>'?'shift':'binary';
   const max=k==='shift'?4096n:64n;
   if(k!=='binary'&&(b<0n||b>max))fail('Unsupported',line,'Use '+op+' with a count from 0 to '+max+'.');
   return constantInteger({k,line,op,a:{k:'num',v:a},b:{k:'num',v:b},n:b});
  }
  const f=visit(e.fn);
  arity(f,e.args.length,line);
  const args=f.bound.concat(e.args.map(visit));
  for(let i=f.bound.length;i<args.length;i++){
   checkArgument(f,i,kind(args[i]),line);
   const bounds=f.bounds?.[i];
   if(bounds&&(args[i]<bounds[0]||args[i]>bounds[1]))
    fail('Range',line,'Argument '+(i+1)+' of '+f.name+' must be in '+bounds[0]+'..'+bounds[1]+'.');
  }
  if(args.length<f.params.length)return {...f,bound:args};
  // Cached constructors share an expression, never another program's fuel.
  const result=f.expr?evaluate(f.expr,args,line,depth+1):f.invoke(args,line,depth+1);
  if(typeof result==='bigint')mismatch(line,f.name+' must return a type.');
  return result;
 }
 // Both type Pair(T) = ... and a single-return def ... -> type use the same evaluator.
 function declare(r,body){
  const fn=r.take('def');
  if(!fn)r.need('type');
  const name=fresh(r),slots=new Map(),params=[],bounds=[];
  if(fn||r.v==='('){
   r.need('(');
   do{
    if(params.length>=limits.params)budget(r.line);
    const p=fresh(r);
    if(slots.has(p)||p===name)fail('Duplicate',r.line,'Repeated name '+p+'.');
    slots.set(p,slots.size);
    let kind='any';
    if(fn||r.v===':'){
     r.need(':');
     if(!['type','int'].includes(r.v))syntax(r.line,'Type functions accept type and int parameters.');
     kind=r.v;r.pos++;
     if(kind==='int'&&r.take('{')){
      const lo=r.literal();r.need('..');const hi=r.literal();r.need('}');
      if(lo>hi)fail('Range',r.line,'The interval is empty.');
      bounds[params.length]=[lo,hi];
     }
    }
    params.push(kind);
   }while(r.take(','));
   r.need(')');
  }
  if(fn){
   r.need('->');r.need('type');r.need(':');r.end();
   if(!body||body.indent!==1||!body.take('return'))syntax(r.line,'A type function has one indented return expression.');
   r=body;
  }else r.need('=');
  const expr=expression(r,slots);
  r.end();
  if(infer(expr,params,r.line)==='int')
   mismatch(r.line,'A type declaration must produce a type or a constructor.');
  const value=params.length?{...constructor(name,params),expr,bounds}:evaluate(expr,[],r.line);
  names.set(name,value);
 }
 function expand(r){
  const start=r.pos;
  let i=start;
  if(Num.hows.includes(r.tok[i])&&r.tok[i+1]!=='('||r.tok[i]==='nonzero')i++;
  const name=r.tok[i];
  if(!names.has(name)&&!inherited(name)&&!((builtins.has(name)||prefixPolicies.has(name))&&r.tok[i+1]==='('))return;
  r.pos=i;
  // Direct annotations leave suffixes to the ordinary declaration parser.
  const value=evaluate(expression(r,new Map(),12,0,false),[],r.line);
  if(value.kind!=='type')mismatch(r.line,'Supply the remaining arguments to '+name+' before using it as a type.');
  output+=value.tokens.length;
  if(output>limits.tokens)budget(r.line);
  const written=r.tok.slice(start,r.pos).map((v,j)=>j&&(r.tok[start+j-1]===','||j===1&&i>start)?' '+v:v).join('');
  r.tok.splice(i,r.pos-i,...value.tokens);
  r.pos=start;
  return written;
 }
 const recordName=name=>{
  const t=names.get(name);
  return t?.form==='record'?t.tokens[0]:name;
 };
 return {declare,expand,addPolicy,policies,recordName,has:name=>names.has(name),get size(){return names.size}};
}
return {create};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=RaptorTypes;
