/* Resolve static function parameters and lift closures to ordinary checked
   functions. Extra scalar parameters carry captured values. */
const Functional=(()=>{
'use strict';
const ident=x=>typeof x==='string'&&/^[a-zA-Z_]\w*$/.test(x);
const join=items=>items.flatMap((x,i)=>i?[',',...x]:x);
const lambda=t=>t[0]==='|'||t[0]==='lambda'&&t[1]!=='('&&t.includes(':');
const bare=name=>({name,before:[],after:[]});
const hidden=f=>[...f.before,...f.after];
const call=(f,args)=>[f.name,'(',...join([...f.before.map(x=>[x]),...args,...f.after.map(x=>[x])]),')'];
function expand(rows,fail,limits,reserved,contracts){
 const possible=new Set(),intrinsics=new Set(['sum','abs','any','all','exact','packed','packed_width','from_bits','pop','enumerate','zip']);
 let active=false;
 for(const {tok:t,indent} of rows){
  if(!indent){
   const i=t.indexOf('def');
   if(i>=0)for(let k=i+3;k<t.length;k++)if(['(',','].includes(t[k-1])&&[',',')'].includes(t[k+1]))possible.add(t[k]);
   if(t.includes('Fn')||t.includes('fn'))active=true;
  }else if(t.some((x,i)=>x==='|'||x==='lambda'||x==='compose'||x==='partial'||possible.has(x)&&t[i+1]==='(')||
      t[0]==='let'&&t.length===4&&t[2]==='='&&ident(t[3]))active=true;
 }
 if(!active)return rows;
 const names=new Set(rows.flatMap(r=>r.tok));
 let serial=0,budget=limits.tokens*4,depth=0;
 const fresh=()=>{let id;do{id='_rf'+serial++}while(names.has(id));names.add(id);return id};
 const error=(line,msg)=>fail('TypeMismatch',line,msg);
 const valid=x=>ident(x)&&!reserved.has(x)&&!/^([ui](8|16|32|64|128)|(wrap|sat)(8|16|32))$/.test(x);
 const charge=(n,line)=>{if((budget-=n)<0)fail('Budget',line,'Function specialization exceeds the compiler budget.')};

 // Commas in a lambda header, type constructor or nested call stay inside
 // the argument. Count the matching delimiters before rewriting the call.
 function list(t,start,line){
  const stack=[')'],args=[];
  let at=start+1,bar=null;
  for(let i=at;i<t.length;i++){
   const token=t[i];
   if(['(','[','{'].includes(token))stack.push({'(':')','[':']','{':'}'}[token]);
   else if([')',']','}'].includes(token)){
    if(stack.pop()!==token)fail('Syntax',line,'Mismatched delimiters in the argument list.');
    if(!stack.length){
     if(i>at)args.push(t.slice(at,i));
     else if(args.length)fail('Syntax',line,'Missing argument.');
     return {args,end:i};
    }
   }else if(stack.length===1){
    if(bar){if(token===bar)bar=null}
    else if(i===at&&(token==='|'||token==='lambda'&&ident(t[i+1])))bar=token==='|'?'|':':';
    else if(token===','){
     if(i===at)fail('Syntax',line,'Missing argument.');
     args.push(t.slice(at,i));at=i+1;
    }
   }
  }
  fail('Syntax',line,'Expected a closing parenthesis.');
 }
 const defs=new Map(),templates=new Map(),factories=new Map(),chunks=[],pre=[];
 // A local type named fn or Fn shadows just that spelling.
 const markers=new Set(['fn','Fn']);
 for(const r of rows)if(!r.indent&&['type','object','record'].includes(r.tok[0]))markers.delete(r.tok[1]);
 for(let i=0;i<rows.length;){
  const r=rows[i],t=r.tok,k=t.indexOf('def'),name=t[k+1];
  if(r.indent||k<0||k>1||t[k+2]!=='('||t.slice(-3).join(' ')==='-> type :'){
   if(chunks.length)fail('Syntax',r.line,'Expected a function declaration.');
   pre.push(r);i++;continue;
  }
  const {args,end}=list(t,k+2,r.line);
  let j=i+1;while(j<rows.length&&rows[j].indent)j++;
  const body=rows.slice(i+1,j),d={r,name,k,args,end,body,slots:[],cache:new Map()};
  if(defs.has(name))fail('Duplicate',r.line,'Duplicate function '+name+'.');
  defs.set(name,d);chunks.push(d);i=j;
 }
 if(!chunks.length)return rows;
 function parseLambda(tokens,line){
  const end=tokens.indexOf(tokens[0]==='|'?'|':':',1);
  if(end<1||end===tokens.length-1)fail('Syntax',line,'Expected a lambda body.');
  const args=tokens.slice(1,end),ns=args.filter((_,i)=>i%2===0);
  if(args.length&&args.length%2===0||args.some((x,i)=>i%2?x!==',':!valid(x))||new Set(ns).size!==ns.length)
   fail('Syntax',line,'Use distinct names for lambda parameters.');
  return {ns,expr:tokens.slice(end+1)};
 }
 // A factory with one returned lambda is a lifted function with the
 // original parameters bound first. Keep its annotations and contracts.
 for(const d of chunks){
  const {tok,line}=d.r,body=d.body[0],ret=body?.tok;
  const annotated=tok.length===d.end+4&&tok[d.end+1]==='->'&&markers.has(tok[d.end+2])&&tok.at(-1)===':';
  const returned=d.body.length===1&&body.indent===1&&ret[0]==='return'&&lambda(ret.slice(1));
  if(!annotated&&(!returned||tok.length!==d.end+2))continue;
  if(!returned||d===chunks.at(-1)||d.k!==0||!valid(d.name))
   error(line,'A function factory needs a single returned lambda and a concrete caller.');
  const {ns,expr}=parseLambda(ret.slice(1),body.line);
  if(ns.some(n=>d.args.some(p=>p[0]===n)))error(line,'A lambda parameter shadows a factory parameter.');
  const name=fresh();
  factories.set(d.name,{name,params:d.args});
  if(contracts.has(d.name))contracts.set(name,contracts.get(d.name));
  d.args=[...d.args,...ns.map(n=>[n])];
  d.r={...d.r,sourceName:d.name,tok:['def',name,'(',...join(d.args),')',':']};
  d.body=[{...body,tok:['return',...expr]}];
 }
 for(const d of chunks){
  for(let i=0;i<d.args.length;i++){
   const p=d.args[i],n=p[0];
   const explicit=p.length===3&&p[1]===':'&&markers.has(p[2]);
   const inferred=p.length===1&&!defs.has(n)&&!intrinsics.has(n)&&d.body.some(({tok})=>tok.some((x,j)=>x===n&&tok[j+1]==='('&&tok[j-1]!=='.'));
   if(explicit||inferred)d.slots.push(i);
  }
  if(d.slots.length){
   if(factories.has(d.name))error(d.r.line,'Use scalar captures for a function factory.');
   if(d===chunks.at(-1))error(d.r.line,'An entry point needs concrete inputs. Give '+d.name+' a caller that supplies its functions.');
   if(new Set(d.args.map(p=>p[0])).size!==d.args.length)fail('Duplicate',d.r.line,'Duplicate parameter.');
   if(!valid(d.name)||d.slots.some(i=>!valid(d.args[i][0])))fail('Syntax',d.r.line,'Expected a function parameter name.');
   templates.set(d.name,d);
  }
 }
 const generated=[],ordinary=[];
 const add=(target,rs)=>{
  for(const row of rs)charge(row.tok.length,row.line);
  target.push(...rs);
 };
 // Install each instance before traversing the body so recursive calls can
 // reuse it. The key describes the function, never the captured values.
 function specialize(d,callbacks,line,annotation){
  const key=JSON.stringify(callbacks.map(f=>[f.name,f.before.length,hidden(f).map(annotation)]));
  if(d.cache.has(key))return d.cache.get(key);
  if(++depth>limits.functions)fail('Budget',line,'Too many nested function specializations.');
  const name=fresh(),params=d.args.filter((p,i)=>!d.slots.includes(i)),bindings=new Map();
  d.cache.set(key,name);
  const extra=x=>{const n=fresh();params.push([n,...annotation(x)]);return n};
  callbacks.forEach((f,i)=>bindings.set(d.args[d.slots[i]][0],{name:f.name,before:f.before.map(extra),after:f.after.map(extra)}));
  if(contracts.has(d.name))contracts.set(name,contracts.get(d.name));
  const {r,k,end}=d;
  const header={...r,sourceName:d.name,tok:[...r.tok.slice(0,k+1),name,'(',...join(params),...r.tok.slice(end)]};
  add(generated,[header,...lower(d,params,bindings)]);
  depth--;
  return name;
 }
 function lower(d,params,bindings){
  const out=[],scopes=[{funcs:bindings,values:new Map(params.map(p=>[p[0],p.slice(1)]))}];
  for(const row of d.body){
   const {tok:t,indent,line}=row;
   if(indent>scopes.length)fail('Syntax',line,'Unexpected indentation.');
   scopes.length=indent;
   const parent=scopes.at(-1),funcs=new Map(parent.funcs),values=new Map(parent.values);
   scopes[indent-1]={funcs,values};
   scopes.push({funcs:new Map(funcs),values:new Map(values)});
   const post=scopes.at(-1);
   const annotation=n=>values.get(n)||[];
   function remember(n,type=annotation(n)){values.set(n,type);post.values.set(n,type)}
   if(t[0]==='for')for(const n of t.slice(1,t.indexOf('in')))if(ident(n))post.values.set(n,[]);
   const emit=tok=>out.push({...row,tok});
   function freeze(expr,type=expr.length===1?annotation(expr[0]):[]){
    const n=fresh();
    emit(['let',n,...type,'=',...expr]);remember(n,type);
    return n;
   }
   function closure(tokens,keep=false){
    if(tokens.length===1){
     const n=tokens[0];
     if(funcs.has(n))return funcs.get(n);
     if((defs.has(n)&&!templates.has(n)&&!factories.has(n)||['abs','min','max'].includes(n))&&!values.has(n))return bare(n);
     error(line,'Expected a function or lambda, received '+n+'.');
    }
    if(factories.has(tokens[0])&&tokens[1]==='('){
     if(!keep)error(line,'Bind the returned function with let before passing it on.');
     const {args,end}=list(tokens,1,line),{name,params}=factories.get(tokens[0]);
     if(end!==tokens.length-1||args.length!==params.length)fail('Arity',line,tokens[0]+' expects '+params.length+' arguments.');
     return {name,before:args.map((a,i)=>freeze(rewrite(a),params[i].slice(1))),after:[]};
    }
    if(!lambda(tokens)&&['partial','compose'].includes(tokens[0])&&tokens[1]==='('&&!defs.has(tokens[0])){
     const {args,end}=list(tokens,1,line);
     if(end!==tokens.length-1||args.length<2)error(line,'Expected '+tokens[0]+'(function, ...).');
     if(tokens[0]==='partial'){
      if(!keep)error(line,'Bind partial with let to evaluate its arguments once.');
      const f=closure(args[0],true);
      return {...f,before:[...f.before,...args.slice(1).map(a=>freeze(rewrite(a)))]};
     }
     if(args.length>limits.expression)fail('Budget',line,'Too many composed functions.');
     const stages=args.map(a=>closure(a,keep)),arg=fresh();
     return lift([arg],stages.reduceRight((e,f)=>call(f,[e]),[arg]),keep);
    }
    if(!lambda(tokens))error(line,'Use a named function, lambda x: expression, or |x| expression.');
    const {ns,expr}=parseLambda(tokens,line);
    if(ns.some(n=>funcs.has(n)))error(line,'A lambda parameter shadows a function binding.');
    return lift(ns,rewrite(expr),keep);
   }
   function lift(args,expr,keep){
    const captures=[];
    for(let i=0;i<expr.length;i++){
     const x=expr[i];
     if(values.has(x)&&!args.includes(x)&&expr[i-1]!=='.'&&expr[i+1]!=='('&&!captures.includes(x))captures.push(x);
    }
    const name=fresh();
    add(generated,[{line,indent:0,sourceName:'lambda at line '+line,tok:['def',name,'(',...join([...args.map(n=>[n]),...captures.map(n=>[n,...annotation(n)])]),')',':']},
                   {line,indent:1,tok:['return',...expr]}]);
    return {name,before:[],after:keep?captures.map(n=>freeze([n])):captures};
   }
   function rewrite(tokens,level=0){
    if(level>limits.expression)fail('Budget',line,'Too many nested higher-order calls.');
    const result=[];
    for(let i=0;i<tokens.length;i++){
     const n=tokens[i],f=funcs.get(n),g=templates.get(n);
     if(factories.has(n)&&tokens[i+1]==='('&&tokens[i-1]!=='.')error(line,'Bind the returned function from '+n+' with let.');
     if((!g&&!f)||tokens[i-1]==='.'){result.push(n);continue}
     if(tokens[i+1]!=='(')error(line,'Function '+n+' must be called or passed to a function parameter.');
     const {args,end}=list(tokens,i+1,line);
     const rec=a=>rewrite(a,level+1);
     if(f)result.push(...call(f,args.map(rec)));
     else{
      if(args.length!==g.args.length)fail('Arity',line,g.name+' expects '+g.args.length+' arguments.');
      const cb=g.slots.map(j=>closure(args[j]));
      const target=specialize(g,cb,line,annotation);
      result.push(...call(bare(target),[...args.filter((a,j)=>!g.slots.includes(j)).map(rec),...cb.flatMap(hidden).map(x=>[x])]));
     }
     i=end;
    }
    if(result.length>limits.tokens)fail('Budget',line,'Too many tokens in a specialized expression.');
    return result;
   }
   const offset=t[0]==='let'?1:0,local=t[offset],rhs=t.slice(offset+2);
   if(t[offset+1]==='='&&(lambda(rhs)||factories.has(rhs[0])&&rhs[1]==='('||!defs.has(rhs[0])&&['partial','compose'].includes(rhs[0])&&rhs[1]==='('||
      rhs.length===1&&(funcs.has(rhs[0])||defs.has(rhs[0])&&!values.has(rhs[0])))){
    if(!valid(local))fail('Syntax',line,'Expected a function binding name.');
    if(values.has(local)||funcs.has(local)||defs.has(local))fail('Duplicate',line,'Function binding '+local+' must have a fresh name.');
    const fn=closure(rhs,true);
    funcs.set(local,fn);post.funcs.set(local,fn);
    continue;
   }
   emit(rewrite(t));
   if(t[offset+1]===':'&&t.includes('=')){
    const findEqual=t.indexOf('=',offset+2);
    const end=t[findEqual-1]==='['?t.indexOf('=',findEqual+1):findEqual;
    remember(t[offset],t.slice(offset+1,end));
   }
   else if(['var','let'].includes(t[0]))remember(t[1]);
   else if(ident(t[0])&&['=',':'].includes(t[1]))remember(t[0]);
  }
  return out;
 }
 for(const d of chunks)if(!d.slots.length)add(ordinary,[d.r,...lower(d,d.args,new Map())]);
 for(const d of templates.values())if(!d.cache.size)error(d.r.line,'Supply at least one concrete function to '+d.name+' so its body can be checked.');
 const result=[...pre,...generated,...ordinary];
 if(result.length>limits.lines||result.reduce((s,r)=>s+r.tok.length,0)>limits.tokens)
  fail('Budget',1,'Function expansion exceeds the source budget.');
 return result;
}
return {expand};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Functional;
