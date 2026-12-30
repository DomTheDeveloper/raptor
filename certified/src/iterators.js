/* Consume one iterator as one checked loop. Keep Python comprehensions
   and existing generator expressions on the ordinary Row.run_ path. */
const Iterators=(()=>{
'use strict';
const ident=t=>typeof t==='string'&&/^[A-Za-z_][A-Za-z0-9_]*$/.test(t);
const closes=new Map([['(',')'],['[',']'],['{','}']]);
const ends=new Set(closes.values());
const adapters=new Set(['map','filter']);
const terminals=new Set(['sum','product','count','any','all','fold']);

function expand(rows,fail,limits,reserved=new Set()){
 if(!rows.some(({tok})=>tok.some((t,i)=>
    t==='.'&&(adapters.has(tok[i+1])||tok[i+1]==='iter'||terminals.has(tok[i+1]))||
    (adapters.has(t)||t==='reduce')&&tok[i+1]==='(')))return rows;
 const used=new Set(rows.flatMap(r=>r.tok)),out=[],declared=new Set();
 for(const {tok,indent} of rows)if(!indent){
  const i=tok.indexOf('def');
  if(i>=0)declared.add(tok[i+1]);
  if(['record','object','type'].includes(tok[0]))declared.add(tok[1]);
 }
 let serial=0,total=0;
 function fresh(){
  let v;do v='_ri'+serial++;while(used.has(v));used.add(v);return v;
 }
 function emit(line,indent,tok){
  total+=tok.length;
  if(indent>limits.nesting||total>limits.tokens||out.length>=limits.lines)
   fail('Budget',line,'Iterator expansion exceeds the compiler budget.');
  out.push({line,indent,tok});
 }
 for(const row of rows){
  const {line,indent,tok}=row;
  const rhs=tok[0]==='return'?1:tok.indexOf('=')+1;
  const a=tok.slice(rhs);
  const method=a.some((t,i)=>t==='.'&&a[i+2]==='('&&
     (a[i+1]==='iter'||terminals.has(a[i+1])||adapters.has(a[i+1])));
  const python=!declared.has(a[0])&&a[1]==='('&&
    (a[0]==='reduce'||['sum','any','all'].includes(a[0])&&adapters.has(a[2])&&a[3]==='('&&!declared.has(a[2]));
  if(!indent||!rhs||(!method&&!python)){emit(line,indent,tok);continue}
  const error=msg=>fail('Syntax',line,msg);
  if(tok[0]!=='return'){
   const name=['let','var'].includes(tok[0])?1:0;
   if(!ident(tok[name])||!['=',':'].includes(tok[name+1]))
    error('Assign an iterator result to a simple name before using it in another statement.');
  }
  const split=(arr,start)=>{
   const stack=[closes.get(arr[start])],args=[];
   let begin=start+1,header='';
   for(let i=begin;i<arr.length;i++){
    const t=arr[i];
    if(stack.length===1&&i===begin&&(t==='|'||t==='lambda'&&ident(arr[i+1])))header=t==='|'?'|':':';
    else if(t===header)header='';
    if(closes.has(t))stack.push(closes.get(t));
    else if(ends.has(t)){
     if(stack.pop()!==t)error('Mismatched iterator delimiters.');
     if(!stack.length){
      if(i>begin||args.length)args.push(arr.slice(begin,i));
      if(args.some(x=>!x.length))error('Missing iterator argument.');
      return {args,end:i+1};
     }
    }else if(t===','&&stack.length===1&&!header){
     args.push(arr.slice(begin,i));begin=i+1;
    }
   }
   error('Unclosed iterator expression.');
  };
  const arity=(name,args,n)=>{
   if(args.length!==n)fail('Arity',line,name+' expects '+n+' argument'+(n===1?'':'s')+'.');
  };
  function invoke(fn,values){
   if(fn.length===1&&ident(fn[0])){
    const args=[values[0]];if(values.length===2)args.push(',',values[1]);
    return [fn[0],'(',...args,')'];
   }
   if(fn[0]!=='lambda'&&fn[0]!=='|')error('Supply a function name or a lambda such as |x| x * x.');
   const end=fn.indexOf(fn[0]==='|'?'|':':',1);
   if(end<2||end===fn.length-1)error('A lambda needs parameters and a body.');
   const names=fn.slice(1,end);
   if(names.length!==2*values.length-1)fail('Arity',line,'This callback needs '+values.length+' parameters.');
   const bind=new Map();
   for(let i=0;i<names.length;i++){
    const t=names[i];
    if(i%2){if(t!==',')error('Separate lambda arguments with commas.');continue}
    if(!ident(t)||reserved.has(t)||t==='lambda')error('Invalid lambda parameter '+t+'.');
    if(bind.has(t))fail('Duplicate',line,'Repeated lambda parameter '+t+'.');
    bind.set(t,values[i/2]);
   }
   // Nested binders need another scope. Keep field names and keyword labels.
   const body=fn.slice(end+1);
   if(body.some(t=>['for','lambda','|'].includes(t)))
    fail('Unsupported',line,'Put a nested callback or comprehension in a named helper.');
   return body.map((t,i)=>bind.has(t)&&body[i-1]!=='.'&&body[i+1]!=='='?bind.get(t):t);
  }
  let source,terminal,args;
  const stages=[];
  if(python){
   const outer=split(a,1);
   if(outer.end!==a.length)error('Assign the complete iterator result before using it in another expression.');
   if(a[0]==='reduce'){
    arity('reduce',outer.args,3);
    const [fn,input,seed]=outer.args;terminal='fold';args=[seed,fn];source=input;
   }else{
    arity(a[0],outer.args,1);
    source=outer.args[0];terminal=a[0];args=[];
   }
   while(adapters.has(source[0])&&source[1]==='('&&!declared.has(source[0])){
    if(stages.length>=limits.expression)fail('Budget',line,'Too many iterator stages.');
    const inside=split(source,1);
    if(inside.end!==source.length)error('Each map or filter needs one callback and one input.');
    arity(source[0],inside.args,2);
    stages.push({name:source[0],fn:inside.args[0]});
    source=inside.args[1];
   }
   stages.reverse();
  }else{
   let i=1,iter=false;
   if(a[0]==='range'&&a[1]==='(')i=split(a,1).end;
   else if(a[0]==='[')i=split(a,0).end;
   source=a.slice(0,i);
   while(i<a.length){
    if(a[i]!=='.'||a[i+2]!=='(')error('Use an iterator as an entire return value or assignment.');
    const name=a[i+1],stage=split(a,i+2);i=stage.end;
    if(name==='iter'&&stages.length===0&&!iter){
     arity(name,stage.args,0);iter=true;
    }else if(adapters.has(name)){
     if(stages.length>=limits.expression)fail('Budget',line,'Too many iterator stages.');
     arity(name,stage.args,1);stages.push({name,fn:stage.args[0]});
    }else if(terminals.has(name)){
     terminal=name;args=stage.args;
     if(i!==a.length)error('The iterator terminal must be last.');
    }else error('Unknown iterator operation '+name+'.');
   }
   if(!terminal)error('Finish the iterator with sum, product, count, fold, any or all.');
  }
  const simple=source.length===1&&ident(source[0]);
  const range=source[0]==='range'&&source[1]==='('&&split(source,1).end===source.length;
  const literal=source[0]==='['&&split(source,0).end===source.length;
  if(!simple&&!range&&!literal)error('Use a collection name, array literal or range as the iterator input.');
  const predicate=terminal==='any'||terminal==='all';
  if(!predicate||args.length)arity(terminal,args,terminal==='fold'?2:predicate?1:0);
  const acc=fresh(),item=fresh();
  // Evaluate the seed once. Materialize literal input before it.
  if(literal){
   const id=fresh();
   emit(line,indent,['let',id,'=',...source]);
   source=[id];
  }
  // Capture computed range bounds in source order, before a possibly
  // effectful fold seed. Preserve literal bounds for static trip counts.
  if(range){
   const bounds=split(source,1).args;
   if(!bounds.length||bounds.length>3)error('Use range(stop), range(start, stop) or range(start, stop, step).');
   source=['range','('];
   bounds.forEach((expr,i)=>{
    if(i)source.push(',');
    if(i===2||expr.length===1||expr.length===2&&expr[0]==='-'&&/^\d+$/.test(expr[1]))source.push(...expr);
    else{
     const bound=fresh();
     emit(line,indent,['let',bound,'=',...expr]);source.push(bound);
    }
   });
   source.push(')');
  }
  const initial=terminal==='fold'?args[0]:predicate?[String(terminal==='all')]:[terminal==='product'?'1':'0'];
  emit(line,indent,['var',acc,'=',...initial]);
  emit(line,indent,['for',item,'in',...source,':']);
  let depth=indent+1,current=item;
  for(const {name,fn} of stages){
   const value=invoke(fn,[current]);
   if(name==='filter'){
    emit(line,depth++,['if',...value,':']);
   }else{
    current=fresh();
    emit(line,depth,['let',current,'=',...value]);
   }
  }
  if(predicate){
   const test=args.length?invoke(args[0],[current]):[current];
   const found=terminal==='any';
   emit(line,depth,['if',...(found?test:['not','(',...test,')']),':']);
   emit(line,depth+1,[acc,'=',String(found)]);
   emit(line,depth+1,['break']);
  }else if(terminal==='fold'){
   emit(line,depth,[acc,'=',...invoke(args[1],[acc,current])]);
  }else{
   emit(line,depth,[acc,terminal==='product'?'*':'+','=',terminal==='count'?'1':current]);
  }
  emit(line,indent,[...tok.slice(0,rhs),acc]);
 }
 return out;
}
return {expand};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Iterators;
