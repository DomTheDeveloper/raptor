/* Raptor exact integers. No source integer is converted through Number.
   Small, explicitly bounded structural counts are host indices. */
const Raptor = (() => {
'use strict';
const VM=typeof module!=='undefined'&&module.exports?require('./vm.js'):ExactVM;
const Term=typeof module!=='undefined'&&module.exports?require('./termination.js'):Termination;
const Post=typeof module!=='undefined'&&module.exports?require('./contracts.js'):Contracts;
const IO=typeof module!=='undefined'&&module.exports?require('./boundary.js'):Boundary;
const Cells=typeof module!=='undefined'&&module.exports?require('./resources.js'):Resources;
const FP=typeof module!=='undefined'&&module.exports?require('./finite.js'):Finite;
const Rel=typeof module!=='undefined'&&module.exports?require('./relations.js'):Relations;
const Steps=typeof module!=='undefined'&&module.exports?require('./walk.js'):Walk;
const Rec=typeof module!=='undefined'&&module.exports?require('./records.js'):Records;
const Vec=typeof module!=='undefined'&&module.exports?require('./vectors.js'):Vectors;
const Fault=typeof module!=='undefined'&&module.exports?require('./fault.js'):Faults;
const Sug=typeof module!=='undefined'&&module.exports?require('./sugar.js'):Sugar;
const Num=typeof module!=='undefined'&&module.exports?require('./numbers.js'):Numbers;
const limits={lines:256,tokens:4096,functions:16,params:64,nesting:10,expression:40,capacity:1000000,budget:100000};
const errors=['DivideByZero','OutOfBounds','Overflow','Underflow','Invalid','Empty','NotFound','Capacity','NumberFormat'];
// The original names are accepted as source aliases. Public diagnostics use Error.
const canonical=tag=>tag.endsWith('Error')&&errors.includes(tag.slice(0,-5))?tag.slice(0,-5):tag;
const streams={read_byte:['ReadError','EndOfFileError'],write_int:['WriteError']};
const sourceError=tag=>['ReadError','WriteError'].includes(tag)||errors.includes(tag)||Object.hasOwn(IO.messages,tag);
const scalar=/^[ui](8|16|32|64|128)$/;
const castName=/^(sat|wrap)(8|16|32)$/;
const built=['ensure','require','min','max','text','nonzero'];
const reserved=new Set(['and','or','not','print','def','if','elif','else','let','var','return','for','while','in','error','range','len','match','err','Result','unsafe','pass','forever','loop','asm','bits','sbits','minint','int','parse_int','read_byte',...built]);
for(const name of ['true','false','finite_int','real','sqrt',...Vec.words,...Cells.words,...Object.keys(IO.ops),'write_int'])reserved.add(name);
const fail=(code,line,message)=>{throw {diagnostic:true,ok:false,code,line,message}};
const syntax=(line,msg)=>fail('Syntax',line,msg);
/* What a function says about halting. A plain def is a halt def. The older
   words finite, open and forever still work.
     halt      every admitted input returns         proof required
     nohalt    no admitted input returns            proof required
     somehalt  every input that meets its condition returns
                                                    proof required
     splithalt some return, all others never do     proof required
     mayhalt   no claim                             nothing required */
const claims={halt:'halt',nohalt:'nohalt',mayhalt:'mayhalt',somehalt:'somehalt',splithalt:'splithalt',finite:'halt',forever:'nohalt',open:'mayhalt'};
function guard(f){
 try{return f()}catch(e){
  if(e&&e.diagnostic===true)return {ok:false,code:e.code,line:e.line,message:e.message};
  if(e instanceof RangeError)return {ok:false,code:'HostLimit',line:0,message:'Host resources exhausted.'};
  return {ok:false,code:'Internal',line:0,message:'Host could not finish this request.'};
 }
}
// Keep the regular expression for literals, quotes and compound punctuation.
// Scan common ASCII identifiers and spaces without allocating regex matches.
const alphaCode=c=>c===95||(c|32)>=97&&(c|32)<=122;
const digitCode=c=>c>=48&&c<=57;
function lines(source){
 if(typeof source!=='string')syntax(1,'Expected program text.');
 const lex=/ +|"[^"]*"|[A-Za-z_][A-Za-z_0-9]*|0[xX][0-9A-Fa-f_]+|0[bB][01_]+|[0-9]+\.[0-9]+|[0-9][0-9_]*|\*\*|<<|>>|\.\.|(?<=[A-Za-z0-9_)\]}])\.(?=[A-Za-z_])|->|==|!=|>=|<=|\?\?|[(){}\[\]:,+*\/%?=<>&|@-]/y;
 let raw=source.replace(/\r\n/g,'\n').split('\n'),out=[],count=0;
 if(raw.length>limits.lines)fail('Budget',257,'Source limit is 256 lines.');
 for(let i=0;i<raw.length;i++){
  let line=i+1,s=raw[i],quoted=false;
  // A # inside print("...") is part of the message. Backslashes are literal.
  if(s.includes('#'))for(let j=0;j<s.length;j++){
   if(s[j]==='"')quoted=!quoted;
   else if(!quoted&&s[j]==='#'){s=s.slice(0,j);break}
  }
  s=s.trimEnd();
  if(!s)continue;
  if(/[^ -~]/.test(s))syntax(line,'Use ASCII tokens and spaces for indentation.');
  let spaces=0;while(s.charCodeAt(spaces)===32)spaces++;
  if(spaces%4)syntax(line,'Each block uses four spaces.');
  if(spaces/4>limits.nesting)fail('Budget',line,'Blocks are nested too deeply.');
  let tok=[],p=spaces;
  while(p<s.length){
   const c=s.charCodeAt(p);
   if(c===32){do p++;while(s.charCodeAt(p)===32);continue}
   if(alphaCode(c)){
    const first=p++;
    while(p<s.length){
     const next=s.charCodeAt(p);
     if(!alphaCode(next)&&!digitCode(next))break;
     p++;
    }
    if(p-first>64||++count>limits.tokens)fail('Budget',line,'Token limit exceeded.');
    tok.push(s.slice(first,p));continue;
   }
   // Punctuation that cannot start a multi-character token. Retain the
   // full lexer for number separators, bases, decimal points and errors.
   if('(){}[]:,+/%&|@'.includes(s[p])||c===61&&s[p+1]!=='='){
    if(++count>limits.tokens)fail('Budget',line,'Token limit exceeded.');
    tok.push(s[p++]);continue;
   }
   if(digitCode(c)){
    let end=p+1;
    while(digitCode(s.charCodeAt(end)))end++;
    if(end===s.length||s[end]!=='.'&&!alphaCode(s.charCodeAt(end))){
     if(++count>limits.tokens)fail('Budget',line,'Token limit exceeded.');
     tok.push(s.slice(p,end));p=end;continue;
    }
   }
   lex.lastIndex=p;let a=lex.exec(s);
   if(!a)syntax(line,'Unexpected character at column '+(p+1)+'.');
   p=lex.lastIndex;if(a[0][0]==' ')continue;
   let t=a[0];
   const numeric=/^\d/.test(t);
   if((t.length>64&&!numeric)||++count>limits.tokens)fail('Budget',line,'Token limit exceeded.');
   if(numeric&&p<s.length&&/\w/.test(s[p]))syntax(line,'Unexpected character after a number at column '+(p+1)+'.');
   if(numeric&&/\D/.test(t)&&!t.includes(".")){
    // 1_000, 0xff and 0b101 are ways to write a number.
    const digits=t.replace(/^0[xXbB]/,'');
    if(!/^[0-9A-Fa-f]+(_[0-9A-Fa-f]+)*$/.test(digits))syntax(line,'Put single underscores between digits.');
    if(t.length>4096)fail('Budget',line,'Token limit exceeded.');
    t=String(BigInt(t.replaceAll('_','')));
   }
   tok.push(t);
  }
  out.push({line,indent:spaces/4,tok});
 }
 if(!out.length)syntax(1,'Write at least one function.');
 return out;
}
const prec=new Map([['or',1],['and',2],['??',4],['==',5],['!=',5],['<',5],['>',5],['<=',5],['>=',5],['&',6],['<<',7],['>>',7],['+',8],['-',8],['*',9],['/',9],['%',9],['**',11]]);
// not binds looser than a comparison. Push it down to the comparisons.
const opposite={'==':'!=','!=':'==','>':'<=','>=':'<','<':'>=','<=':'>'};
function negate(e){
 if(e.k==='logic')return {...e,op:e.op==='and'?'or':'and',a:negate(e.a),b:negate(e.b)};
 // Keep both negations until the operand has been checked as a bool.
 if(['name','call','truth','not','ternary','prop','index','pick','do','field'].includes(e.k)){sugar=true;return {k:'not',a:e,line:e.line}}
 if(e.k!=='binary'||!opposite[e.op])fail('TypeMismatch',e.line,'Use not with a comparison.');
 return {...e,op:opposite[e.op]};
}
function conjuncts(e){
 const out=[],pending=[e];
 while(pending.length){
  const x=pending.pop();
  if(x.k==='logic'&&x.op==='and')pending.push(x.b,x.a);
  else out.push(x);
 }
 return out;
}
// Include calls in conditions, array elements and both grid coordinates.
const calls=e=>any(e,x=>x.k==='call');
// Like sugar.js, treat only these reserved primitives as effect-free.
// Their arguments must still be visited, e.g. min(pop(xs), 1).
const hasEffects=e=>any(e,x=>x.k==='prop'||x.k==='call'&&!['len','min','max','bits','sbits'].includes(x.name));
// xs[-1] is the last element. Only a constant can count from the end.
const behind=(name,e)=>e?.k==='num'&&e.v<0n?{k:'binary',op:'-',line:e.line,a:{k:'call',name:'len',line:e.line,args:[{k:'name',name,line:e.line}]},b:{k:'num',v:-e.v,line:e.line}}:e;
const ident=s=>typeof s=='string'&&/^[A-Za-z_][A-Za-z0-9_]*$/.test(s);
// Record types of the source being parsed, and whether it uses any field.
let known=new Map(),dotted=false;
// Named constants, and whether the function being parsed uses a form that sugar.js lowers.
let consts=new Map(),sugar=false,exactReader,exactBuiltin,exactSteps,localPi;
function readExact(row,definition=false){
 if(!exactReader){
  const lib=typeof module!=='undefined'&&module.exports?require('./exact.js'):typeof RaptorExact!=='undefined'?RaptorExact:null;
  if(!lib)fail('Unsupported',row.line,'Load exact.js for compile-time exact arithmetic.');
  exactReader=lib.context(fail);
 }
 const value=exactReader.read(row,consts,definition,localPi);
 if(!definition)exactSteps.push('Exact · Line '+row.line+' reduces to '+value.v+' at compile time.');
 return value;
}
// Number types that the source brought in from Rust, and whether any number can wrap.
let brought=new Map(),numbers=false;
let typeSpace,policyPrelude;
const Policies=typeof module!=='undefined'&&module.exports?require('./policies.js'):typeof RaptorPolicies!=='undefined'?RaptorPolicies:null;
function standardPolicies(){
 if(policyPrelude)return policyPrelude;
 if(typeof module==='undefined'||!module.exports){
  // Older browser bundles provide only the primitive conversions.
  return ['Wrap','Clamp','Fit','Unlim'].map(name=>({name,how:name.toLowerCase()}));
 }
 const source=require('node:fs').readFileSync(require.resolve('./policies.rap'),'utf8');
 policyPrelude=lines(source).map(row=>Policies.read(new Row(row),null,fail));
 return policyPrelude;
}
const policyToken=v=>Num.hows.includes(v)||typeSpace?.policies.has(v);
const exactLength=t=>t==='=';
function rejectLengthComparison(op,line){
 if(prec.get(op)===5)syntax(line,'Length comparisons were removed. Use Array(T, n) for an exact size, Buffer(T, n) for a capacity, or require len(xs) for a condition.');
}
// Distinguish the older int[lo..hi] scalar spelling from an array length.
const intervalAt=(tok,i)=>tok[i+(tok[i]==='-'?2:1)]==='..';
// Structural sizes use the same integer arithmetic as named constants. Keep
// intermediate values bounded too, before a second exponentiation can grow them.
function constantInteger(e,name){
 const line=e.line;
 function fold(x){
  if(x.k==='num')return x.v;
  if(x.k==='cast'&&name)syntax(line,'Give the constant a type instead, such as const '+name+': u8 = 5.');
  let v;
  if(x.k==='power')v=fold(x.a)**BigInt(x.n);
  else if(x.k==='shift')v=x.op==='<<'?fold(x.a)<<BigInt(x.n):fold(x.a)>>BigInt(x.n);
  else{
   if(x.k!=='binary'||!['+','-','*','/','%'].includes(x.op))syntax(line,name?
    'A constant is a number, or arithmetic on numbers and earlier constants.':
    'An array length needs a compile-time integer. Use a requirement such as "require len(xs) <= n" for a runtime limit.');
   const a=fold(x.a),b=fold(x.b);
   if((x.op==='/'||x.op==='%')&&!b)fail('DivideByZero',line,'The divisor is zero.');
   v=x.op==='+'?a+b:x.op==='-'?a-b:x.op==='*'?a*b:x.op==='/'?a/b:a%b;
  }
  if(!name&&(v>=(1n<<16384n)||v<=-(1n<<16384n)))fail('Budget',line,'Length expression is too large.');
  return v;
 }
 return fold(e);
}
const oldNames={flow:'wrap',noflow:'fit',nowrap:'fit',safenum:'fit'};
class Row {
 constructor(row){
  Object.assign(this,row);this.pos=0;
  this.tok.forEach((v,i)=>{const now=oldNames[v],t=this.tok[i+1];if(now&&t&&(t==='int'||Num.scalar.test(t)||brought.has(t)))syntax(this.line,v+' is now called '+now+'. Write '+now+' '+t+'.')});
 }
 get v(){return this.tok[this.pos]}
 bad(why){syntax(this.line,why)}
 take(x){if(this.v!==x)return false;this.pos++;return true}
 need(x){if(!this.take(x))syntax(this.line,'Expected '+x+' here.')}
 end(){if(this.v!==undefined)syntax(this.line,'Unexpected token '+this.v+'.')}
 name(){
  let s=this.v;
  if(s==='pi')localPi=true;
  if(consts.has(s))syntax(this.line,s+' is a constant. Choose another name.');
  if(brought.has(s))syntax(this.line,s+' is a number type here. Choose another name.');
  if(!ident(s)||reserved.has(s)||scalar.test(s)||castName.test(s))syntax(this.line,ident(s)?s+' is a word of the language. Choose another name.':'Expected a name here.');
  this.pos++;return s;
 }
 literal(){
  const negative=this.take('-'),s=consts.get(this.v)?.text??this.v;
  if(!s||!/^-?\d+$/.test(s)||s===this.v&&s[0]==='-')syntax(this.line,'Expected a decimal integer.');
  this.pos++;
  return negative?-BigInt(s):BigInt(s);
 }
 num(most=limits.budget){
  const n=this.literal();
  if(n<0n||n>BigInt(most))fail('Budget',this.line,'This structural count exceeds the compiler budget.');
  return Number(n);
 }
 /* wrap u8, clamp u8, unlim u8, fit u8, or u8 alone. A type from Rust wraps unless
    the source says otherwise. Any other is fit. See numbers.js. */
 how(){
  const v=this.v,next=this.tok[this.pos+1];
  if(!policyToken(v)||!ident(next)||next!=='int'&&!Num.scalar.test(next)&&!brought.has(next)&&!known.has(next)&&!['nonzero','text','bool'].includes(next))return null;
  this.pos++;return v;
 }
 sized(how,binding){   // a number type by its name. False if this is something else.
  const t=this.v,own=brought.get(t);
  if(!own&&!scalar.test(t)&&!(how&&Num.scalar.test(t))){
   if(Num.scalar.test(t)&&this.tok[this.pos+1]!=='(')syntax(this.line,t+' is a Rust type. Write from rust import '+t+' above the first function.');
   return false;
  }
  this.pos++;this.limit(how||own?.how||'fit',own?own.lo:Num.range(t)[0],own?own.hi:Num.range(t)[1],(how&&how!==own?.how&&(own||how!=='fit')?(typeSpace?.policies.get(how)?.name||how)+' ':'')+t,own?own.base:t,binding);
  return true;
 }
 limit(how,lo,hi,say,name,binding){
  if(how==='unlim'){binding.declaration='int';return}   // no limit is what an int has
  binding.domain=[lo,hi];binding.declaration=say;
  if(how!=='fit'){binding.num={lo,hi,how,name,say};numbers=true}
 }
 // Only ranges accept braces. Keep the same canonical declaration for both
 // spellings, including arithmetic on values from different declarations.
 interval(how,binding,close){
  const lo=this.literal();this.need('..');const hi=this.literal();this.need(close);
  if(lo>hi)fail('Range',this.line,'The interval is empty.');
  const said='int['+lo+'..'+hi+']';
  this.limit(how||'fit',lo,hi,(how&&how!=='fit'?(typeSpace?.policies.get(how)?.name||how)+' ':'')+said,said,binding);
 }
 // The opening bracket has been consumed. Keep exactness separate from
 // capacity, as required by the checker, list lowering and native ABI.
 lengthSpec(){
  rejectLengthComparison(this.v,this.line);
  const exact=this.take('='),wasSugar=sugar;
  const n=constantInteger(this.expr(6));
  sugar=wasSugar;this.need(']');
  if(n<1n||n>BigInt(limits.capacity))fail('Budget',this.line,'Array size must be in 1..'+limits.capacity+'.');
  return {n:Number(n),exact};
 }
 expandType(){return typeSpace?.expand(this)}
 type(slice=false,binding={}){
  this.expandType();
  const how=this.how();
  if(this.take('nonzero'))binding.nonzero=true;
  const t=this.v,wide=scalar.test(t)||brought.has(t)||Num.scalar.test(t);
  if(how&&!wide&&(binding.nonzero||t!=='int'))syntax(this.line,'Only a number with a size can be '+how+', such as '+how+' u8 or '+how+' int[0..9].');
  if(wide){   // u8 is int[0..255]. Arithmetic stays exact, and a value has to fit where it is stored.
   if(binding.nonzero)syntax(this.line,'Write nonzero int, or a range such as int[1..255].');
   this.sized(how,binding);return this.many(slice,binding);
  }
  if(t==='bool'&&!known.has(t)){
   if(binding.nonzero)syntax(this.line,'Only integers can be nonzero.');
   this.pos++;sugar=true;binding.bool=true;binding.domain=[0n,1n];binding.declaration='bool';return this.many(slice,binding);
  }
  if(known.has(t)&&!binding.nonzero){
   this.pos++;binding.record=t;binding.declaration=t;
   if(!this.take('['))return t;
   if(!slice)fail('Unsupported',this.line,'Record arrays can be parameters and local variables.');
   const {n,exact}=this.lengthSpec();
   if(slice==='local'&&!exact)syntax(this.line,'Give a local record array an exact size, such as Array('+t+', 10).');
   if(exact)binding.exact=n;
   binding.declaration=t+'['+(exact?'=':'')+n+']';
   return t+'['+n+']';
  }
  if(t==='num'||t==='number')syntax(this.line,'Use const name: '+t+' = ... for exact constants. Runtime integers use int.');
  if(t!=='int'&&!(slice&&t==='text'))syntax(this.line,'Expected int, nonzero int, a collection'+(known.size?', text or one of the records '+[...known.keys()].join(', ')+'.':' or text.'));
  this.pos++;
  binding.declaration=(binding.nonzero?'nonzero ':'')+t;
  if(t==='text'&&binding.nonzero)syntax(this.line,'Only integers can be nonzero.');
  if(t==='int'&&this.take('{')){
   if(binding.nonzero)syntax(this.line,'Expected nonzero int without a range.');
   this.interval(how,binding,'}');
   return this.many(slice,binding);
  }
  if(how==='wrap'&&this.v!=='[')fail('NoModulus',this.line,'An int has no size, so it has nowhere to wrap. Name one, such as wrap u32 or wrap int{0..9}.');
  if(how==='clamp'&&this.v!=='[')syntax(this.line,'An int has no size, so it has no nearest value. Name one, such as clamp u32 or clamp int{0..9}.');
  if(!this.take('['))return t;
  if(binding.nonzero)syntax(this.line,'Expected nonzero int without a range.');
  if(slice&&(t==='text'||!intervalAt(this.tok,this.pos))){
   if(how)syntax(this.line,'An int has no size. Name one, such as '+how+' u8[=10] or '+how+' int[0..9][=10].');
   return this.elements(t,t,binding,slice);
  }
  this.interval(how,binding,']');
  return this.many(slice,binding);
 }
 // The rest of an array type after its [: how many elements, and maybe how many columns.
 elements(t,said,binding,slice){
  // [] omits the bound. At an external boundary the language limit still
  // applies. A local binding gets its room from the operations on it.
  if(t==='int'&&this.take(']')){
   sugar=true;binding.inferred=true;binding.declaration=said+'[]';
   return 'int['+limits.capacity+']';
  }
  const {n,exact}=this.lengthSpec();
  if(exact&&t==='int'&&this.v==='['&&exactLength(this.tok[this.pos+1])){
   // Rows and columns. sugar.js keeps them in one array.
   this.pos++;const {n:m}=this.lengthSpec();sugar=true;
   if(n<1||m<1||n*m>limits.capacity)fail('Budget',this.line,'Slice capacity must be in 1..'+limits.capacity+'.');
   binding.grid=[n,m];binding.exact=n*m;binding.declaration=said+'[='+n+'][='+m+']';return 'int['+n*m+']';
  }
  if(exact)binding.exact=n;
  else if(slice==='local'){
   if(t!=='int')syntax(this.line,'Local text arrays need an exact size.');
   binding.inferred=true;binding.cap=n;sugar=true;
  }
  binding.declaration=said+'['+(exact?'=':'')+n+']';
  return t+'['+n+']';
 }
 // Does an array type stand here?
 many_(){
  let i=this.pos;while(['wrap','clamp','fit','unlim'].includes(this.tok[i]))i++;
  if(!ident(this.tok[i]||''))return false;i++;
  if(this.tok[i]==='{'){
   const end=this.tok.indexOf('}',i);
   return end!==-1&&this.tok[end+1]==='[';
  }
  if(this.tok[i]!=='[')return false;
  if(!intervalAt(this.tok,i+1))return true;
  for(i++;i<this.tok.length&&this.tok[i]!==']';i++);return this.tok[i+1]==='[';
 }
 // u8[=100] is an array in which every element is a u8. cells says what an element may be.
 many(slice,binding){
  if(this.v!=='[')return 'int';
  if(!slice)syntax(this.line,'Use an array parameter or a local declaration, such as xs: Array('+binding.declaration+', 10).');
  this.pos++;const {domain,num,bool,declaration}=binding;for(const k of ['domain','num','bool'])delete binding[k];
  if(domain)binding.cells={domain,declaration,...(num?{num}:{}),...(bool?{bool}:{})};
  sugar=true;return this.elements('int',declaration,binding,slice);
 }
 path(){
  const out=[];
  while(this.take('.')){dotted=true;out.push(this.name())}
  return out.length?out:undefined;
 }
 /* u8(x) is x as a u8, int(x) is x as a plain integer, and u8.MAX is a number. */
 cast(depth){
  const {line,pos}=this,how=this.how(),t=this.v,after=this.tok[this.pos+1],e={k:'cast',line};
  if(t==='int'&&(after==='{'||after==='[')){
   this.pos+=2;this.interval(how,e,after==='{'?'}':']');
  }else{
   if(t!=='int'&&!Num.scalar.test(t)&&!brought.has(t)||!['(','.'].includes(after)||t==='int'&&(how||after==='.')){this.pos=pos;return null}
   if(t==='int'){this.pos++;e.declaration='int'}
   else if(!this.sized(how,e))syntax(line,t+' is a Rust type. Write from rust import '+t+' above the first function.');
  }
  sugar=true;numbers=true;
  if(this.take('.')){
   if(!['MAX','MIN'].includes(this.v))syntax(line,'Write '+t+'.MAX or '+t+'.MIN.');
   if(!e.domain)syntax(line,t+' is unlim here, so it has no '+(this.v==='MAX'?'largest':'smallest')+' value.');
   return {k:'num',v:e.domain[this.tok[this.pos++]==='MAX'?1:0],line,...(e.num?{num:e.num}:{})};
  }
  this.need('(');e.a=this.expr(0,depth+1);this.need(')');return e;
 }
 expr(min=0,depth=0){
  const line=this.line;
  if(depth>limits.expression)fail('Budget',line,'Expression is too deep.');
  let e;
  if(this.take('not')){if(min>3)syntax(line,'Put parentheses around not.');e=negate(this.expr(3,depth+1))}
  else if(this.take('(')){e=this.expr(0,depth+1);this.need(')')}
  else if(this.v==='-'&&(!/^\d+$/.test(this.tok[this.pos+1])||this.tok[this.pos+2]==='**')){
   this.pos++;
   e={k:'binary',op:'-',a:{k:'num',v:0n,line},b:this.expr(10,depth+1),line};
  }
  else if(this.v?.startsWith('"')){e={k:'literalText',value:this.v.slice(1,-1),line};this.pos++;dotted=true}
  else if(this.v==='true'||this.v==='false'){e={k:'truth',v:this.v==='true',line};this.pos++;sugar=true}
  else if(exactBuiltin&&this.v==='exact'&&this.tok[this.pos+1]==='('){
   this.pos+=2;e=readExact(this);this.need(')');if(e.k==='truth')sugar=true;
  }
  else if(consts.get(this.v)?.value)syntax(line,'Use a number constant inside exact(...).');
  else if(consts.has(this.v)){const n=consts.get(this.v).num;e={k:'num',v:this.literal(),line,...(n?{num:n}:{})}}
  else if(e=this.cast(depth)){}
  else if(this.take('[')){
   e={k:'items',items:[],line};sugar=true;
   if(!this.take(']')){
    e.items.push(this.expr(0,depth+1));if(this.v==='for')return this.each(e.items[0],line,depth);
    while(this.take(','))e.items.push(this.expr(0,depth+1));this.need(']');
   }
   if(e.items.length>256)fail('Budget',line,'An array written out holds at most 256 elements.');
   if(e.items.length&&this.take('[')){const [index,to]=this.places(depth);if(to)syntax(line,'Give this array a name first, such as let a = [1, 2, 3].');e={k:'pick',a:e,index,line}}   // [1, 0, -1][d]
  }
  else if(this.v=='-' || (this.v&&/^\d+$/.test(this.v))){
   e={k:'num',v:this.literal(),line};
  }else if(ident(this.v)){
   let name=this.v;this.pos++;
   if(this.take('(')){
    let args=[],names=[];
    if(!this.take(')')){
     do {
      if(this.tok[this.pos+1]==='='&&ident(this.v)){
       if(!known.has(name))syntax(line,'Only a record constructor takes named values.');
       dotted=true;names[args.length]=this.name();this.pos++;
      }
      args.push(this.expr(0,depth+1));
      if(this.v==='for'&&args.length===1&&!names.length&&['sum','max','min','any','all'].includes(name)){
       const x=name==='max'||name==='min'?this.best(name,this.each(args[0],line,depth,')'),line):this.run_(name,args[0],line,depth);
       return this.rest(x,min,depth);
      }
     } while(this.take(','));
     this.need(')');
    }
    e={k:'call',name,args,line};if(names.length)e.names=names;
    if((name==='packed_width'||name==='from_bits')&&args[0]?.k==='name')
     e.objectType=typeSpace?.recordName(args[0].name)??args[0].name;
    if((name==='max'||name==='min')&&args.length===1&&!names.length)return this.rest(this.best(name,args[0],line),min,depth);
    if(name==='abs'||name==='sum'||args.length>2&&(name==='min'||name==='max'))sugar=true;
    if(this.take('[')){   // f(n)[i]: one element of the array that f returns
     const [index,to]=this.places(depth);
     if(to)e=this.slice(e,index,to,line);else{e={k:'pick',a:e,index,line};sugar=true}
     if(!to&&this.take('[')){e.more=this.expr(0,depth+1);this.need(']')}
    }
   }else if(this.take('[')){
    const [index,to]=this.places(depth);e=to?this.slice({k:'name',name,line},index,to,line):{k:'index',name,index:behind(name,index),line};
    if(!to&&this.take('[')){e.more=this.expr(0,depth+1);this.need(']');sugar=true}
   }else e={k:'name',name,line};
  }else syntax(line,'Expected an expression.');
  return this.rest(e,min,depth);
 }
 // What follows a value: fields, ? and operators.
 rest(e,min,depth){
  const {line}=e;
  if(e.k==='name'&&this.v==='.'&&this.tok[this.pos+1]==='pop'){
   this.pos+=2;this.need('(');this.need(')');e={k:'call',name:'pop',args:[e],line};sugar=true;
  }
  while(e.k==='do'&&e.kind==='array'&&this.take('[')){const [from,to]=this.places(depth);if(!to)syntax(line,'Give this list a name first, such as let part = ...');e=this.slice(e,from,to,line)}
  for(const name of this.path()||[])e={k:'field',a:e,name,line};
  while(true){
   if(this.take('?')){e={k:'prop',a:e,line};continue}
   if((this.v==='in'||this.v==='not'&&this.tok[this.pos+1]==='in')&&min<=5){
    const not=this.take('not');this.pos++;e=this.among(e,line,depth);if(not)e=negate(e);continue;
   }
   let op=this.v,p=prec.get(op);if(p===undefined||p<min)break;
   this.pos++;
   if(op==='**'||op==='<<'||op==='>>'||op==='&'){
    // These take a constant on the right, so that the result is a sum of products.
    const right=this.expr(op==='**'?p:p+1,depth+1),n=right.k==='num'?right.v:null;sugar=true;
    if(op==='&'){
     if(n===null||n<0n||n&(n+1n))fail('Unsupported',line,'Use & with a constant such as 1, 7 or 255, which keeps the lowest bits.');
     e={k:'mask',a:e,m:n+1n,line};
    }else if(n===null||n<0n||n>64n)fail('Unsupported',line,'Use '+op+' with a constant from 0 to 64. A loop can do the rest.');
    else e=op==='**'?{k:'power',a:e,n:Number(n),line}:{k:'shift',op,a:e,n:Number(n),line};
    continue;
   }
   if(p===5){
    const b=this.expr(p+1,depth+1);let out={k:'binary',op,a:e,b,line},last=b;
    // a < b < c means a < b and b < c.
    while(prec.get(this.v)===5){
     if(calls(last))syntax(line,'Give the value in the middle a name first.');
     const next=this.tok[this.pos++],c=this.expr(p+1,depth+1);
     out={k:'logic',op:'and',a:out,b:{k:'binary',op:next,a:structuredClone(last),b:c,line},line};last=c;
    }
    e=out;continue;
   }
   e={k:p<3?'logic':'binary',op,a:e,b:this.expr(p+1,depth+1),line};
  }
  if(min===0&&this.take('if')){
   const c=this.expr(1,depth+1);this.need('else');sugar=true;
   e={k:'ternary',c,a:e,b:this.expr(0,depth+1),line};
  }
  return e;
 }
 /* Forms with statements of their own: { k:'do', body, e, kind }. The body runs, and e is the
    value. sugar.js puts the body in front of the statement that uses it. Its names start with
    $, which no program can write, so they are never the names of something else. */
 do(kind,body,e,line){sugar=true;return {k:'do',kind,body,e,line}}
 // A value under a name. A name or a constant stays what it is.
 as(name,e,body){
  if(e.k==='name'||e.k==='num')return e;
  body.push({k:'let',line:e.line,name,e});return {k:'name',name,line:e.line};
 }
 // [i], [i:j], [:j], [i:] or [:], after the first bracket. The second place is null for one index.
 places(depth){
  const line=this.line,zero={k:'num',v:0n,line};let from=zero;
  if(this.v!==':')from=this.expr(0,depth+1);
  if(!this.take(':')){this.need(']');return [from,null]}
  if(this.take(']'))return [from,{k:'end'}];
  const to=this.expr(0,depth+1);if(this.v===':')syntax(line,'A slice has a start and an end, and no step.');
  this.need(']');return [from,to];
 }
 // xs[a:b]: a list with the elements from place a up to b.
 slice(a,from,to,line){
  const body=[],src=this.as('$from',a,body);
  // xs[-2:] starts two places before the end, and xs[:-1] stops one place before it.
  const place=(e,name)=>e.k==='num'&&e.v<0n?{k:'call',name:'max',line,args:[{k:'num',v:0n,line},behind(src.name,e)]}:e.k==='end'?null:this.as(name,e,body);
  const lo=place(from,'$start'),hi=place(to,'$stop');
  body.push({k:'vec',op:'slice',line,name:'$part',from:src.name,lo,hi,wide:true});
  return this.do('array',body,{k:'name',name:'$part',line},line);
 }
 // [e for x in xs if c]: a list that a loop fills.
 each(e,line,depth,end=']'){
  const body=[],s={line,k:'for'};this.pos++;this.head(s,body,'$over',depth+1);
  const when=this.take('if')?this.expr(1,depth+1):null;
  if(this.v==='for')syntax(line,'One for in each list. Write the loops out, with append, for more.');
  this.need(end);
  if(s.range&&JSON.stringify(s.range,(k,v)=>typeof v==='bigint'?String(v):v).includes('"name":"'+s.name+'"'))syntax(line,'Choose another name than '+s.name+' for the loop. The range already uses it.');
  const add={k:'vec',op:'append',line,name:'$list',e};
  // What holds in every trip is known, unless the list is not all that changes.
  if(!any([e,when],x=>x.k==='call'&&x.name==='pop'))s.into={k:'name',name:'$list',line};
  s.body=when?[{k:'if',line,e:when,yes:[add],no:[]}]:[add];
  return this.do('array',[...body,{k:'vec',op:'list',line,name:'$list',items:[],wide:true,open:true},s],{k:'name',name:'$list',line},line);
 }
 // sum(e for x in xs if c), any(c for x in xs) and all(c for x in xs), without a list.
 run_(name,e,line,depth){
  const body=[],s={line,k:'for'};this.pos++;this.head(s,body,'$over',depth+1);
  const when=this.take('if')?this.expr(1,depth+1):null;
  if(this.v==='for')syntax(line,'One for in each '+name+'(...). Write the loops out for more.');
  this.need(')');
  if(s.range&&JSON.stringify(s.range,(k,v)=>typeof v==='bigint'?String(v):v).includes('"name":"'+s.name+'"'))syntax(line,'Choose another name than '+s.name+' for the loop. The range already uses it.');
  const only=x=>when?[{k:'if',line,e:when,yes:x,no:[]}]:x,me={k:'name',name:'$'+name,line};
  if(name==='sum'){
   s.body=only([{k:'set',line,name:me.name,e:{k:'binary',op:'+',a:me,b:e,line}}]);
   return this.do('int',[...body,{k:'var',type:'int',declaration:'int',line,name:me.name,e:{k:'num',v:0n,line}},s],{...me},line);
  }
  const start={k:'truth',v:name==='all',line},found={k:'truth',v:name==='any',line};
  s.body=only([{k:'if',line,e:name==='any'?e:negate(e),yes:[{k:'set',line,name:me.name,e:found},{k:'break',line}],no:[]}]);
  return this.do('bool',[...body,{k:'var',line,name:me.name,e:start},s],{...me},line);
 }
 // x in xs: a loop that stops where x is found.
 among(x,line,depth){
  if(this.take('range')){
   this.need('(');const ends=[this.expr(0,depth+1)];if(this.take(','))ends.push(this.expr(0,depth+1));this.need(')');
   if(ends.length<2)ends.unshift({k:'num',v:0n,line});
   const body=[],v=this.as('$item',x,body);
   // Construct the range before testing it. The first comparison may
   // short-circuit, but it cannot suppress a call in the upper bound.
   if(hasEffects(ends[1]))ends.forEach((e,i)=>ends[i]=this.as('$bound'+i,e,body));
   const t={k:'logic',op:'and',line,a:{k:'binary',op:'<=',a:ends[0],b:v,line},b:{k:'binary',op:'<',a:v,b:ends[1],line}};
   return body.length?this.do('bool',body,t,line):t;
  }
  const over=this.expr(6,depth+1),body=[],v=this.as('$item',x,body);
  if(over.k==='items'){
   if(!over.items.length)syntax(line,'Nothing is in an empty array.');
   // List elements are evaluated in order even when the first one matches.
   const items=over.items.some(hasEffects)?over.items.map((e,i)=>this.as('$element'+i,e,body)):over.items;
   const t=items.map(y=>({k:'binary',op:'==',a:v,b:y,line})).reduce((a,b)=>({k:'logic',op:'or',a,b,line}));
   return body.length?this.do('bool',body,t,line):t;
  }
  const from=this.as('$among',over,body),at={k:'name',name:'$at',line};
  if(from.k!=='name')syntax(line,'Write an array or range(...) after in.');
  const more={k:'binary',op:'<',line,a:at,b:{k:'call',name:'len',line,args:[from]}};
  body.push({k:'var',counts:true,type:'int',declaration:'int',line,name:'$at',e:{k:'num',v:0n,line}},
   {k:'while',line,tells:[{k:'binary',op:'>=',a:at,b:{k:'num',v:0n,line},line}],e:{k:'logic',op:'and',line,a:more,b:{k:'binary',op:'!=',line,a:{k:'index',line,name:from.name,index:at},b:v}},body:[{k:'set',line,name:'$at',e:{k:'binary',op:'+',a:at,b:{k:'num',v:1n,line},line}}]});
  return this.do('bool',body,structuredClone(more),line);
 }
 // max(xs) and min(xs) of an array.
 best(name,a,line){
  const body=[],from=this.as('$from',a,body),me={k:'name',name:'$best',line};
  if(from.k!=='name')syntax(line,'Give '+name+' two numbers or an array.');
  body.push({k:'var',type:'int',declaration:'int',line,name:'$best',e:{k:'index',line,name:from.name,best:name,index:{k:'num',v:0n,line}}},
   {k:'for',line,tells:[{k:'best',name:'$best',line}],name:'$x',from:from.name,body:[{k:'set',line,name:'$best',e:{k:'call',name,line,args:[me,{k:'name',name:'$x',line}]}}]});
  return this.do('int',body,me,line);
 }
 /* for x in range(a, b), for x in xs, or for i, x in enumerate(xs), after the word for. An
    array that has no name yet gets one. */
 head(s,before,each,depth=0){
  const r=this,{line}=s;
  s.name=r.name();if(r.take(','))s.at=s.name,s.name=r.name();
  r.need('in');
  const array=()=>{const e=r.expr(1,depth);if(e.k==='name')s.from=e.name;else{s.from=each;before.push({k:'let',line,name:each,e});sugar=true}};
  if(s.at){
   if(!r.take('enumerate'))syntax(line,'Two names need enumerate, as in for i, x in enumerate(a):');
   r.need('(');array();r.need(')');sugar=true;
  }
  else if(r.take('range')){
   r.need('(');const list=[];do list.push(r.expr(0,depth));while(list.length<3&&r.take(','));r.need(')');
   let step=1n,start={k:'num',v:0n,line},stop=list[0];
   if(list.length>1)[start,stop]=list;
   if(list.length>2){if(list[2].k!=='num'||!list[2].v)syntax(line,'The step is a constant and not 0.');step=list[2].v}
   // A larger literal range may enter analysis only as a fold candidate.
   // compile() refuses to release the program if its loop survives.
   if(start.k==='num'&&stop.k==='num'){
    const distance=step>0n?stop.v-start.v:start.v-stop.v,width=step>0n?step:-step;
    if(distance>1000000000n*width)fail('Budget',line,'Too many iterations.');
    if(distance>BigInt(limits.budget)*width)s.pendingRange=true;
   }
   if(step===1n&&start.k==='num'&&stop.k==='num'){
    s.start=start.v;const span=stop.v-s.start;
    s.count=span<=0n?0:Number(span);
   }else{s.range=[start,stop,step];sugar=true}
  }
  else array();
 }
}
// A measure or condition in a hint names a record field directly.
const joined=e=>e.k==='field'?{k:'name',name:joined(e.a).name+'.'+e.name,line:e.line}:{...e,...(e.a?{a:joined(e.a)}:{}),...(e.b?{b:joined(e.b)}:{}),...(e.args?{args:e.args.map(joined)}:{})};
function createTypes(){
 const Types=typeof module!=='undefined'&&module.exports?require('./types.js'):typeof RaptorTypes!=='undefined'?RaptorTypes:null;
 return Types?.create({fail,syntax,ident,scalar,Num,known,brought,consts,limits,prec,constantInteger,rejectLengthComparison,prelude:standardPolicies(),
  foundation:typeof module!=='undefined'&&module.exports?require('./foundation.js'):typeof RaptorFoundation!=='undefined'?RaptorFoundation:null,
  readTypes:source=>lines(source).map(row=>new Row(row))});
}
// Plugin selection is immutable for the lifetime of all compiler caches.
// Hook state belongs to this parse only, including retries and nested probes.
const plugins=typeof module!=='undefined'&&module.exports?require('./plugins.js').active():[];
function parse(source,modes=new Map(),prove=true,entry,dry){
 if(!stages||typeof source!=='string')return parseRows(lines(source),modes,prove,entry,dry);
 // Inference, effects and lowering can depend on any declaration. Keep the
 // entire source and every retry choice in the key, including the entry slice.
 const inputs=[source,[...modes],prove===false,entry===undefined?[]:[entry],dry?[...dry]:[]];
 return stages.memo('types',inputs,()=>{
  const rows=stages.memo('source',source,()=>lines(source));
  return parseRows(rows,modes,prove,entry,dry);
 });
}
function parseRows(src,modes,prove,entry,dry){
 let pos=0,fns=[];
 const node=typeof module!=='undefined'&&module.exports;
 const effects=node?require('./effectcheck.js'):typeof EffectCheck!=='undefined'?EffectCheck:null;
 const passes=[];
 for(const plugin of plugins){
  const state=plugin.prepare?plugin.prepare(src,fail):{};
  if(!state)continue;
  if(state.rows)src=state.rows;
  passes.push({plugin,state});
 }
 let contracts=new Map();
 if(src.some(r=>!r.indent&&(r.tok[0]==='@'||r.tok[0]==='pure'))){
  if(!effects)fail('Unsupported',1,'Load effectcheck.js for effect contracts.');
  ({rows:src,contracts}=effects.prepare(src,fail));
 }
 for(const {plugin,state} of passes)if(plugin.expand)src=plugin.expand(src,state,fail);
 if(src.some(r=>r.indent&&r.tok.some(t=>['.','map','filter','reduce'].includes(t)))){
  const iter=node?require('./iterators.js'):typeof Iterators!=='undefined'?Iterators:null;
  if(iter)src=iter.expand(src,fail,limits,reserved);
 }
 if(node)src=require('./functional.js').expand(src,fail,limits,reserved,contracts);
 else if(typeof Functional!=='undefined')src=Functional.expand(src,fail,limits,reserved,contracts);

 const initial=new WeakSet();
 exactReader=null;exactSteps=[];localPi=false;
 // Keep existing functions and constructors named exact callable.
 exactBuiltin=!src.some(({tok,indent})=>!indent&&(
  ['def','object','record'].includes(tok[0])&&tok[1]==='exact'||tok[1]==='def'&&tok[2]==='exact'));
 known=new Map();dotted=false;consts=new Map();sugar=false;brought=new Map();numbers=false;
 typeSpace=createTypes();
 sugar=false;numbers=false;
 let stack=null,compact=false,live=false,loop=false,recursion=false,hinted=false;
 while(pos<src.length && !src[pos].indent && ['compact','service','stack'].includes(src[pos].tok[0])){
  const r=new Row(src[pos++]);
  if(r.take('stack')){if(stack!==null)fail('Duplicate',r.line,'Declare the stack budget once.');stack=r.num()}else if(r.take('compact')){
   if(compact)fail('Duplicate',r.line,'Repeated compact directive.');
   compact=true;live=r.take('live');
  }else{
   r.need('service');
   if(r.take('loop')&&!loop)loop=true;
   else if(r.take('recursion')&&!recursion)recursion=true;
   else syntax(r.line,'Choose service loop or service recursion once.');
  }
  r.end();
 }
 if(pos===src.length)syntax(1,'Expected a function after directives.');

 function block(level){
  let stmts=[];
  while(pos<src.length&&src[pos].indent>=level){
   let r=new Row(src[pos++]),line=r.line,s={line};
   if(r.indent!=level)syntax(line,'Unexpected indentation.');
   const alone=r.tok.length===1,plain=!['=','[','.','+','-','*','/','%',','].includes(r.tok[1]);
   if(alone&&['break','continue','pass'].includes(r.v)){s.k=r.tok[r.pos++];sugar=true}
   else if(r.v==='assert'&&plain){r.pos++;s.k='assert';s.e=r.expr();sugar=true}
   else if(Vec.parse(r,s,()=>block(level+1))){}
   else if(Cells.parse(r,s,()=>block(level+1))){}
   else if(r.take('return')){s.k='return';if(r.pos===r.tok.length){s.bare=true;s.e={k:'num',v:0n,line}}else s.e=r.expr()}
   else if(r.v==='ensure'&&r.tok.slice(r.pos+1,r.pos+5).join(' ')==='result == sum ('){
    r.pos+=5;s.k='ensure';s.sum=true;s.e=r.expr();r.need('for');s.index=r.name();r.need('in');r.need('range');r.need('(');s.count=r.name();r.need(')');r.need(')');
   }
   else if(r.v==='require'||r.v==='ensure'){
    s.k=r.tok[r.pos++];s.e=r.expr();
    const parts=conjuncts(s.e);s.e=parts.pop();
    for(const e of parts)stmts.push({line,k:s.k,e});
   }
   else if(['decreases','invariant'].includes(r.v)&&!['=','+','-','*','/','%','[','.'].includes(r.tok[r.pos+1])){
    // Hints for the prover. They are proved like everything else, and cost nothing at run time.
    s.k=r.tok[r.pos++];
    if(s.k==='decreases'){s.es=[];do s.es.push(joined(r.expr()));while(r.take(','))}
    else s.es=conjuncts(r.expr()).map(joined);
   }
   else if(r.take('print')){
    s.k='print';r.need('(');
    if(r.v?.startsWith('"')){s.text=r.v.slice(1,-1);r.pos++}
    else s.e=r.expr();
    r.need(')');
   }
   else if(r.v==='int'||(Num.hows.includes(r.v)&&(ident(r.tok[r.pos+1])))||(r.v==='nonzero'&&r.tok[r.pos+1]!=='=')){
    s.k='var';s.type=r.type(false,s);s.name=r.name();
    const op=['+','-','*','/','%'].includes(r.v)?r.tok[r.pos++]:null;
    r.need('=');s.e=r.expr();
    if(op)s.e={k:'binary',line,op,a:{k:'name',line,name:s.name},b:s.e};
   }else if(r.v=='let'||r.v=='var'||ident(r.v)&&!reserved.has(r.v)&&r.tok[1]===':'){
    s.k=r.v==='let'||r.v==='var'?r.tok[r.pos++]:'var';s.name=r.name();
    if(r.take(':')){
     r.expandType();
     if(r.take('minint'))s.minimum=true;
     else s.type=r.type(s.k==='var'||r.tok.includes('[',r.pos)?'local':false,s);
     if(s.domain||s.cells)sugar=true;
    }
    if(s.k==='let'&&s.exact){s.frozen=true;sugar=true}
    if(s.exact)s.k='array';
    const op=['+','-','*','/','%'].includes(r.v)?r.tok[r.pos++]:null;
    r.need('=');s.e=r.expr();
    if(op)s.e={k:'binary',line,op,a:{k:'name',line,name:s.name},b:s.e};
    // Without a type, the value decides.
    if(!s.type&&!s.minimum&&(s.k==='var'||s.e.k==='logic'||s.e.k==='binary'&&prec.get(s.e.op)===5))sugar=true;
   }else if(r.take('match')){
    s.k='match';s.e=r.expr();r.need(':');r.end();s.arms=[];
    if(src[pos]?.indent===level+1&&src[pos].tok[0]==='case'){
     s.k='cases';sugar=true;
     while(pos<src.length&&src[pos].indent===level+1){
      const h=new Row(src[pos++]),arm={line:h.line};h.need('case');
      if(!h.take('_')){arm.values=[];do{const v=h.expr(6);if(v.k!=='num'&&v.k!=='truth')syntax(h.line,'A case is an integer, true, false or _.');arm.values.push(v)}while(h.take('|'))}
      h.need(':');h.end();arm.body=block(level+2);s.arms.push(arm);
     }
    }
    while(pos<src.length&&src[pos].indent===level+1){
     let h=new Row(src[pos++]);let arm={line:h.line};
     if(h.take('ok')){
      arm.tag='Ok';h.need('(');arm.name=h.name();if(h.take(':')){arm.type=h.type(false,arm);sugar=true;if(!arm.domain)syntax(h.line,'Give the value a range here, such as ok(x: u8) or ok(x: int[0..100]).')}
     }else{
      h.need('err');h.need('(');arm.tag=canonical(h.name());
      if(arm.tag!='_'&&!sourceError(arm.tag))fail('UnknownError',arm.line,'Unknown error '+arm.tag+'.');
     }
     h.need(')');h.need(':');h.end();arm.body=block(level+2);s.arms.push(arm);
    }
   }else if(r.take('if')){
    s.k='if';s.e=r.expr();r.need(':');r.end();s.yes=block(level+1);s.no=[];
    // Each elif is the false arm of the preceding condition. Reuse
    // branch refinement, definite return analysis and work accounting.
    let tail=s,arms=1;
    while(pos<src.length&&src[pos].indent===level&&src[pos].tok[0]==='elif'){
     const alt=new Row(src[pos++]);alt.need('elif');
     if(++arms>limits.nesting)fail('Budget',alt.line,'Too many elif branches.');
     const branch={k:'if',line:alt.line,e:alt.expr(),no:[]};
     alt.need(':');alt.end();branch.yes=block(level+1);tail.no=[branch];tail=branch;
    }
    if(pos<src.length&&src[pos].indent==level&&src[pos].tok[0]=='else'){
     let alt=new Row(src[pos++]);alt.need('else');alt.need(':');alt.end();tail.no=block(level+1);
    }
   }else if(r.take('for')){
    s.k='for';r.head(s,stmts,'$each'+line);
    r.need(':');r.end();s.body=block(level+1);hints(s);
   }else if(r.v=='while'||r.v=='forever'){
    s.k=r.v;r.pos++;
    if(s.k=='while'){
     if(r.v==='true'&&r.tok[r.pos+1]===':'){r.pos++;s.k='forever'}
     else s.e=r.expr();
    }
    r.need(':');r.end();s.body=block(level+1);hints(s);
    // A test with statements of its own, such as x in xs, is the first thing in each trip. What comes before it stays the test.
    const own=x=>any(x,y=>y.k==='do'||y.k==='call'&&y.name==='pop');
    if(s.e&&own(s.e)){
     const all=conjuncts(s.e),at=all.findIndex(own);
     // A bound can lead a pure "k in xs and k < limit" so termination
     // remains visible. Never move it ahead of pop(), I/O or other effects.
     const plain=e=>['num','name'].includes(e.k)||e.k==='binary'&&!'/%'.includes(e.op)&&e.op!=='**'&&plain(e.a)&&plain(e.b);
     const rest=all.slice(at),tests=rest.some(hasEffects)?all:
      [...all.slice(0,at),...rest.filter(plain),...rest.filter(e=>!plain(e))];
     const n=tests.findIndex(own);
     s.body=[...tests.slice(n).map(e=>({k:'if',line,e:negate(e),yes:[{k:'break',line}],no:[]})),...s.body];
     if(n)s.e=tests.slice(0,n).reduce((a,b)=>({k:'logic',op:'and',a,b,line}));else{delete s.e;s.k='forever'}
    }
   }else if(['while','loop','forever'].includes(r.v))fail('Unbounded',line,'Expected a statement.');
   else if(['unsafe','asm'].includes(r.v))fail('Unsafe',line,'This profile has no raw pointers or assembly.');
   else{
    s.k='set';
    // sort(xs) on a line of its own. What it returns, if anything, is left alone.
    if(ident(r.v)&&!reserved.has(r.v)&&r.tok[r.pos+1]==='('){s.k='let';s.name='$done'+line;s.act=true;s.e=r.expr();r.end();stmts.push(s);continue}
    s.name=r.name();
    if(r.take('[')){s.k='put';s.index=behind(s.name,r.expr());r.need(']');if(r.take('[')){s.more=r.expr();r.need(']');sugar=true}}
    if(r.v===','){
     // a, b = b, a computes every value before it changes anything.
     const place=(name,index,more)=>index?{k:'index',line,name,index,...(more?{more}:{})}:{k:'name',line,name};
     s={line,k:'assign',to:[place(s.name,s.index,s.more)],es:[]};sugar=true;
     while(r.take(',')){const name=r.name(),at=[];while(at.length<2&&r.take('[')){at.push(at.length?r.expr():behind(name,r.expr()));r.need(']')}s.to.push(place(name,...at))}
     r.need('=');do s.es.push(r.expr());while(r.take(','));
     if(s.es.length!==s.to.length)syntax(line,'Give '+s.to.length+' values for '+s.to.length+' names.');
     r.end();stmts.push(s);continue;
    }
    const path=r.path();if(path)s.path=path;
    const inside=e=>(path||[]).reduce((a,name)=>({k:'field',a,name,line}),e);
    const op=['+','-','*','/','%'].includes(r.v)?r.tok[r.pos++]:null;
    r.need('=');s.e=r.expr();
    if(!op&&!path&&s.k==='set')initial.add(s);
    if(s.k==='put'){
     // The read and write of a[i][j] += x share one address. If j has
     // effects, capture i first in case j changes what i reads.
     if(op&&(calls(s.index)||calls(s.more))){
      for(const key of ['index','more'])if(s[key]&&!['name','num'].includes(s[key].k)){
       const name='$'+key+line;
       stmts.push({k:'let',line,name,type:'int',e:s[key]});s[key]={k:'name',line,name};
      }
     }
     s.at={k:'index',line,name:s.name,index:s.index,...(s.more?{more:s.more}:{})};
    }
    if(op)s.e={k:'binary',line,op,a:inside(s.k==='put'?{...s.at}:{k:'name',line,name:s.name}),b:s.e};
   }
   r.end();stmts.push(s);
  }
  if(!stmts.length)syntax(src[pos-1].line,'An indented block is required.');
  return stmts;
 }
 // A loop starts with its hints: invariant conditions and one decreases list.
 function hints(s){
  while(['invariant','decreases'].includes(s.body[0]?.k)){
   const h=s.body.shift();
   if(h.k==='invariant')(s.keeps??=[]).push(...h.es.map(e=>({line:h.line,e})));
   else if(s.k==='for')syntax(h.line,'A for loop always ends. It needs no decreases.');
   else if(s.decreases)syntax(h.line,'Write one decreases line, with commas between the measures.');
   else s.decreases=h.es;
  }
  if(!s.body.length)syntax(s.line,'The loop needs a statement after its hints.');
  if(s.keeps)hinted=true;
 }
 while(pos<src.length){
  let r=new Row(src[pos++]),line=r.line;
  if(fns.length>=limits.functions)fail('Budget',line,'Too many functions.');
  if(r.indent)syntax(line,'Start functions at the left margin.');
  if(r.v==='policy'){
   if(!typeSpace||!Policies)fail('Unsupported',line,'Load types.js and policies.js to define a policy.');
   if(fns.length)syntax(line,'Declare policies before runtime functions.');
   const blockForm=r.tok.at(-1)===':',previous={sugar,numbers,localPi};
   const policy=Policies.read(r,blockForm&&src[pos]?new Row(src[pos++]):null,fail);
   ({sugar,numbers,localPi}=previous);
   if(src[pos]?.indent)syntax(src[pos].line,'A policy has one return expression.');
   typeSpace.addPolicy(policy);
   continue;
  }
  if(r.v==='type'||r.v==='def'&&r.tok.slice(-3).join(' ')==='-> type :'){
   if(!typeSpace)fail('Unsupported',line,'Load types.js to use compile-time types.');
   if(fns.length)syntax(line,'Declare types before the first runtime function.');
   typeSpace.declare(r,r.v==='def'&&src[pos]?new Row(src[pos++]):null);
   if(src[pos]?.indent)syntax(src[pos].line,'A type function has exactly one return expression.');
   continue;
  }
  if(['class','struct'].includes(r.v))syntax(line,'Write record '+(ident(r.tok[1])?r.tok[1]:'Name')+': and then one field per line, such as x: int.');
  if(r.v==='from'&&r.tok[1]?.[0]==='"')fail('Import',line,'The command line tool certified/src/raptor reads '+r.tok[1].slice(1,-1)+'. Its command inline FILE writes the numbers into the source for any other tool.');
  if(r.v==='from'&&r.tok[1]==='rust'){
   r.pos+=2;r.need('import');
   if(fns.length||known.size||typeSpace?.size||[...consts.values()].some(c=>!c.rust))syntax(line,'Import from Rust at the top, before anything else.');
   do{
    const first=Num.hows.includes(r.v)?r.tok[r.pos++]:null;
    if(r.take('const')){   // const LIMIT: u32 = 4096, a number with its Rust type
     const name=r.name(),of={};r.need(':');const t=r.v;if(!Num.scalar.test(t))syntax(line,'A constant from Rust has an integer type, such as u32.');
     r.pos++;const [lo,hi]=Num.range(t);r.limit(first||'wrap',lo,hi,(first&&first!=='wrap'?first+' ':'')+t,t,of);r.need('=');const v=r.literal();
     if(v<lo||v>hi)fail('Range',line,v+' does not fit '+t+'. It goes from '+lo+' to '+hi+'.');
     consts.set(name,{text:v.toString(),num:of.num,rust:true});continue;
    }
    const t=r.v;
    if(!Num.scalar.test(t))syntax(line,'Import a Rust integer type: u8 to u128, i8 to i128, usize or isize.');
    r.pos++;const name=r.take('as')?r.name():t;
    if(brought.has(name))fail('Duplicate',line,name+' is already imported. Give one of them another name, such as '+t+' as other.');
    const [lo,hi]=Num.range(t);brought.set(name,{lo,hi,how:first||'wrap',base:t});
   }while(r.take(','));
   r.end();numbers=true;continue;
  }
  if(['record','object'].includes(r.v)&&r.tok[1]!=='('){
   r.pos++;const name=r.name(),fields=[];r.need(':');r.end();
   if(known.has(name)||typeSpace?.has(name))fail('Duplicate',line,'A type already has this name.');
   if(fns.length)syntax(line,'Declare records before the first function.');
   while(pos<src.length&&src[pos].indent===1){
    const f=new Row(src[pos++]),field={name:f.name()};
    f.need(':');f.expandType();if(ident(f.v)&&f.v!=='bool'&&!reserved.has(f.v)&&!known.has(f.v)&&!scalar.test(f.v)&&!brought.has(f.v)&&!Num.scalar.test(f.v)&&!Num.hows.includes(f.v))syntax(f.line,'A field is an integer or a record declared above. '+f.v+' is neither.');
    if(f.take('text')){field.type='text';field.declaration='text'}
    else field.type=f.type(false,field);
    f.end();
    if(fields.some(x=>x.name===field.name))fail('Duplicate',f.line,'This field name is already used.');
    fields.push(field);
   }
   if(!fields.length)syntax(line,'Give the record at least one field.');
   known.set(name,{line,fields});continue;
  }
  if(['unsafe','asm'].includes(r.v))fail('Unsafe',line,'This profile has no assembly.');
  if(r.v==='const'){
   r.pos++;const name=r.name(),of={};
   if(typeSpace?.has(name))fail('Duplicate',line,'A type already has this name.');
   if(r.v===':'){r.pos++;r.expandType();r.pos--}
   // Keep num contextual, including existing Rust aliases named num.
   if(r.v===':'&&(r.tok[r.pos+1]==='number'||r.tok[r.pos+1]==='num'&&!brought.has('num'))){
    if(fns.length)syntax(line,'Declare constants before the first function.');
    r.pos+=2;r.need('=');consts.set(name,readExact(r,true));r.end();continue;
   }
   if(r.take(':')){
    if(r.v==='int'||policyToken(r.v)&&r.tok[r.pos+1]==='int')r.type(false,of);
    else if(!r.sized(r.how(),of))syntax(line,'A constant uses num, int or a sized type such as u32.');
   }
   r.need('=');
   if(fns.length)syntax(line,'Declare constants before the first function.');
   const value=constantInteger(r.expr(),name);r.end();sugar=false;
   if(value.toString().length>4096)fail('Budget',line,'This constant is too large.');
   if(of.domain&&(value<of.domain[0]||value>of.domain[1]))fail('Range',line,value+' does not fit '+of.declaration+'. It goes from '+of.domain[0]+' to '+of.domain[1]+'.');
   consts.set(name,{text:value.toString(),num:of.num});continue;
  }
  const modifier=Object.hasOwn(claims,r.v)?claims[r.v]:null;
  if(modifier)r.pos++;
  if(['while','loop'].includes(r.v))fail('Unbounded',line,'Expected a function declaration.');

  sugar=false;
  localPi=false;
  r.need('def');let name=r.name(),params=[];r.need('(');
  if(!r.take(')')){
   do{
    const parameter={name:r.name()};
    if(r.take(':')){
     const written=r.expandType();
     parameter.type=r.type('parameter',parameter);
     if(written)parameter.writtenType=written;
    }
    params.push(parameter);
    if(params.length>limits.params)fail('Budget',line,'At most '+limits.params+' arguments per function.');
   }while(r.take(','));
   r.need(')');
  }
  const unit=r.v===':'||r.v==='when';
  const result={};let type='int',maybe=false;
  if(!unit){
   r.need('->');r.expandType();maybe=r.take('Result');
   if(maybe){r.need('[');r.expandType()}
   if(maybe&&r.take('text')){type='text';result.declaration='text'}else{
    const at=r.pos;
    if(r.v==='int'&&r.tok[at+1]==='['&&exactLength(r.tok[at+2])&&!maybe){r.type('local',result);result.result=result.exact;delete result.exact;sugar=true;if(result.result>32||result.grid){result.gives={n:result.result,exact:true,grid:result.grid};delete result.result}}
    else if(!maybe&&r.many_()){   // any other array: the caller gives the place for it
     const of={},t=r.type(true,of);if(!t.startsWith('int['))syntax(line,'A function can return an array of numbers or of bools. Put the fields of a record into arrays of their own.');
     result.gives={n:Number(/\d+/.exec(t)[0]),exact:!!of.exact,cells:of.cells,grid:of.grid};result.declaration=of.declaration;sugar=true;
    }
    else type=r.type(false,result);
   }if(maybe)r.need(']');
  }
  if(maybe&&result.domain)sugar=true;
  if(modifier==='nohalt'&&maybe)fail('NotForever',line,'A nohalt function cannot promise a Result. Omit its return annotation.');
  let when=null;
  if(r.v==='when'){
   r.pos++;when=conjuncts(r.expr());sugar=true;
   if(!['somehalt','splithalt'].includes(modifier))syntax(line,'Only somehalt def and splithalt def take a condition after when.');
  }else if(modifier==='somehalt')syntax(line,'A somehalt function names the inputs that halt, as in somehalt def f(n: int) -> int when n >= 0:. To claim that every input is decided, use splithalt def.');
  r.need(':');r.end();hinted=false;
  const body=[...(when||[]).map(e=>({line,k:'require',when:true,e})),...block(1)],f={name,line,params,unit,maybe,type,modifier,...result,returns:{type,...result},body,id:fns.length,hinted,sugar};if(r.sourceName)f.sourceName=r.sourceName;if(exactSteps.length)f.exactSteps=exactSteps.splice(0);fns.push(f);
  const at=body.findIndex(s=>!['require','ensure'].includes(s.k));
  if(body[at]?.k==='decreases'){f.decreases=body[at].es;f.decreasesLine=body[at].line;body.splice(at,1);if(!body.length)syntax(line,'The function needs a statement after its hints.')}
 }
 Sug.infer(fns,initial,consts,known,limits.capacity,fail);
 for(const {plugin,state} of passes)plugin.inferred?.(fns,state,fail);
 if(effects)effects.check(fns,contracts,fail,IO.ops);
 else if(fns.some(f=>f.gives))fail('Unsupported',1,'Load effectcheck.js to validate array-returning calls.');
 fns=Sug.order(Sug.grow(fns,fail),fail);
 for(const {plugin,state} of passes)plugin.ordered?.(fns,state,fail);
 Sug.give(fns,fail);
 // A helper without a result works on the arrays that it is given, or prints.
 for(const f of fns.slice(0,-1))if(f.unit&&f.modifier!=='nohalt'){f.unit=false;f.quiet=true}
 Sug.mark(fns,fail);
 // An analysis of one function needs only what comes before it.
 if(entry!==undefined)fns.length=fns.findIndex(f=>f.name===entry)+1;
 if(!fns.length)syntax(src.at(-1).line,'Write at least one function.');
 fns.stack=stack;fns.records=known;fns.fields=dotted;fns.numbers=numbers;
 const main=fns.at(-1),legacy=loop||recursion;
 if(legacy&&main.modifier)fail('Policy',main.line,'Choose either a function modifier or a legacy service directive.');
 for(const f of fns){
  f.compact=compact;f.live=live;
  f.claim=f.modifier||(f===main&&legacy?'mayhalt':'halt');
  f.mode=modes.get(f.id)||(f===main&&legacy||['somehalt','splithalt'].includes(f.claim)||prove===false&&f.modifier==='mayhalt'?'open':f.claim==='nohalt'?'forever':'finite');
  f.service=f.mode!=='finite';
 }
 if(main.quiet){main.unit=true;delete main.quiet}
 if(main.gives&&entry===undefined)fail('TypeMismatch',main.line,'The last function is the entry point and returns an integer. Return one element.');
 for(const f of fns)if(f.unit||f.quiet){
  f.body.push({k:'return',implicit:true,e:{k:'num',v:0n,line:f.line},line:f.line});
 }
 for(const f of fns)any(f.body,s=>{
  if(s.pendingRange){f.pendingRange=s.line;delete s.pendingRange}
  return false;
 });
 Num.lower(fns,fail,dry,typeSpace?.policies,Policies);
 Sug.lower(fns,fail);
 for(const {plugin,state} of passes)plugin.lowered?.(fns,state,fail);
 return fns;
}
// null denotes an open end. Each fact over-approximates the possible values.
const low=(a,b)=>a===null||b===null?null:(a<b?a:b);
const high=(a,b)=>a===null||b===null?null:(a>b?a:b);
const abs=x=>x<0n?-x:x;
function Z(lo=null,hi=null,nz=false,errs=[]){
 return {t:'int',lo,hi,nz:nz||(lo!==null&&lo>0n)||(hi!==null&&hi<0n),errs};
}
const singleton=x=>Z(x,x);
const fixed=x=>x.lo!==null&&x.lo===x.hi;
const unsafe=(v,code,at)=>({...v,errs:[code],at});
const unite=(a,b)=>Z(low(a.lo,b.lo),high(a.hi,b.hi),a.nz&&b.nz);
function decl(p){
 if(p.type==='int')return Z(p.floor??p.domain?.[0]??null,p.ceiling??p.domain?.[1]??null,!!p.nonzero);
 return {t:p.type,exact:p.exact,cap:p.type==='text'?null:BigInt(p.type.match(/\d+/)[0]),...(p.cells?{cells:p.cells.domain}:{}),errs:[]};
}
/* at lists the numbered checks of this place, see fault.js. open answers for them
   when the ordinary rules have no proof. */
function within(a,p,line,proved=()=>false,at,open=()=>false){
 const target=decl(p);
 // A place for at most 1000 elements also takes an array of at most 100.
 const kind=t=>t.startsWith('text')?'text':t.startsWith('int[')?'int[]':t,room=kind(target.t)==='int'||target.cap===null||a.cap!=null&&a.cap<=target.cap;
 if(kind(target.t)!==kind(a.t)||!room||target.exact&&target.exact!==a.exact)fail('TypeMismatch',line,'Expected '+(p.writtenType||p.declaration)+'.'+(kind(target.t)===kind(a.t)&&!target.exact&&a.cap!=null?' This one can have '+a.cap+' elements.':''));
 if(target.cells&&!(a.cells&&a.cells[0]>=target.cells[0]&&a.cells[1]<=target.cells[1]))fail('TypeMismatch',line,'Expected '+(p.writtenType||p.declaration)+'. '+(a.cells?'These elements can be '+a.cells[0]+' to '+a.cells[1]+'.':'The elements of this array can be any size.'));
 const outside=(target.lo!==null&&(a.lo===null||a.lo<target.lo))||(target.hi!==null&&(a.hi===null||a.hi>target.hi));
 // A proved value also takes the declared range from here on.
 const over=target.hi!==null&&(a.hi===null||a.hi>target.hi),under=target.lo!==null&&(a.lo===null||a.lo<target.lo),zero=!!p.nonzero&&!a.nz;
 if((p.nonzero&&!a.nz||outside)&&(proved()||open(at,{over,under,zero},line,target)))return {...a,lo:a.lo===null||target.lo!==null&&a.lo<target.lo?target.lo:a.lo,hi:a.hi===null||a.hi>target.hi&&target.hi!==null?target.hi:a.hi,nz:a.nz||!!p.nonzero};
 if(p.nonzero&&!a.nz)fail('Nonzero',line,'The argument must be nonzero.');
 if(outside)try{fail('Range',line,'Cannot establish the input range for '+(p.original||p.name||p.declaration).replace(/^\$r\d+\./,'field ')+'. '+(over?'It may be above '+target.hi:'')+(over&&under?' or below '+target.lo:under?'It may be below '+target.lo:'')+'.')}catch(e){e.spot={of:p.of||(p.params?'return:'+p.name:p.name+'@'+p.line),over,under};throw e}
 return a;
}
/* What goes into an array of u8 has to fit, like what goes into a u8 variable. So it
   goes through one: a[i] = x becomes let c: u8 = x and a[i] = c. All checks of a
   variable apply, and what is read from the array is known to fit. */
function guarded(fn){
 let serial=0;
 const block=(body,outer)=>{
  const env=new Map(outer),out=[];
  for(const s of body){
   if(s.k==='array')env.set(s.name,s.cells&&{...s.cells,of:s.name+'@'+s.line});
   const c=(s.k==='array'||s.k==='put')&&env.get(s.name);
   if(c&&!(s.e.k==='num'&&s.e.v>=c.domain[0]&&s.e.v<=c.domain[1])){
    const name='$cell'+serial++;out.push({k:'let',line:s.line,name,original:s.k==='put'?Num.show(s.at):s.name,type:'int',domain:c.domain,declaration:c.declaration,of:c.of,e:s.e,...s.k==='put'&&s.at.index.k==='num'?{into:{name:s.name,place:s.at.index.v}}:{}});
    out.push({...s,e:{k:'name',name,line:s.line}});continue;
   }
   const t={...s};for(const k of ['body','yes','no'])if(Array.isArray(s[k]))t[k]=block(s[k],env);
   if(s.arms)t.arms=s.arms.map(a=>({...a,body:block(a.body,env)}));out.push(t);
  }
  return out;
 };
 const any=body=>fn.params.some(p=>p.changed&&p.cells)||body.some(s=>s.k==='array'&&s.cells||[s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].some(b=>Array.isArray(b)&&any(b)));
 if(any(fn.body))fn.body=block(fn.body,new Map(fn.params.filter(p=>p.changed&&p.cells).map(p=>[p.name,{...p.cells,of:p.name+'@'+fn.line}])));
}
function strict(a,line){
 if(a.errs.length&&a.from)fail(a.errs[0],line,a.from+' may return an error. Handle it with match, or pass it on with ? from a function that returns a Result.');
 if(a.errs[0]==='OutOfBounds'&&a.at?.over)fail('OutOfBounds',line,'This may have more than '+a.at.over+' elements, the most that the function returns.');
 if(a.errs.length)fail(a.errs[0],line,({
  DivideByZero:a.at?.b?.k==='name'&&/^[a-zA-Z_]\w*$/.test(a.at.b.name)
    ? 'The divisor '+a.at.b.name+' may be zero. Handle zero first, or use "require '+a.at.b.name+' != 0" for a nonzero input.'
    : 'The divisor may be zero. Prove it is nonzero or handle zero before division.',
  OutOfBounds:'The index may be outside this array. Prove membership before indexing.',
  Empty:'The list may be empty. Check its length first.',
  Capacity:'The list may be full. Check its length first, or give it more room, such as list xs: int[1000] = [].',
  NumberFormat:'The text may be malformed. Handle the error at the input boundary.'
 })[a.errs[0]]||'This operation can fail. Handle the error explicitly.');
 return a;
}
function numeric(a,line){
 if(a.t!=='int')fail('TypeMismatch',line,'Expected an integer.');
 return a;
}
const huge=1n<<65536n,half=1n<<65535n;   // 65536 characters in base 2, the sign included
function math(a,b,op,line){
 const combine=(x,y,f)=>x===null||y===null?null:f(x,y);
 const add=(x,y)=>combine(x,y,(u,v)=>u+v);
 const sub=(x,y)=>combine(x,y,(u,v)=>u-v);
 if((op==='+'||op==='-')&&fixed(b)&&b.lo===0n)return a;
 if(op==='+'&&fixed(a)&&a.lo===0n)return b;
 if(op==='+')return Z(add(a.lo,b.lo),add(a.hi,b.hi));
 if(op==='-')return Z(sub(a.lo,b.hi),sub(a.hi,b.lo),fixed(a)&&a.lo===0n&&b.nz);
 if(op==='*'){
  if((fixed(a)&&!a.lo)||(fixed(b)&&!b.lo))return singleton(0n);
  const ends=[a.lo,a.hi,b.lo,b.hi];
  // Widen expensive products to an unbounded fact. Execution stays exact.
  if(ends.includes(null)||ends.some(x=>x>=huge||x<=-half))return Z(null,null,a.nz&&b.nz);
  if(a.lo>=0n&&b.lo>=0n&&a.lo<=a.hi&&b.lo<=b.hi)return Z(a.lo*b.lo,a.hi*b.hi,a.nz&&b.nz);
  const ps=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi];
  return Z(ps.reduce(low),ps.reduce(high),a.nz&&b.nz);
 }
 if(op==='/'||op==='%'){
  if(fixed(b)&&b.lo===0n)fail('DivideByZero',line,'This divisor is always zero.');
  if(!b.nz){   // whatever the divisor is, the result is no larger than the dividend
   if(a.lo===null||a.hi===null)return unsafe(Z(),'DivideByZero');
   const m=high(abs(a.lo),abs(a.hi)),either=op==='/'&&!(b.lo!==null&&b.lo>=0n);
   return unsafe(either?Z(-m,m):Z(low(a.lo,0n),high(a.hi,0n)),'DivideByZero');
  }
  // No number is in this range, so no run gets here, and an end may be zero.
  if(b.lo!==null&&b.hi!==null&&b.lo>b.hi)return Z();
  // A nonzero requirement can leave zero as an interval endpoint. The
  // closest admissible integer is then 1 (or -1 on the negative side).
  // Keep the divisor's sign when deriving the quotient bounds below.
  if(b.lo===0n)b={...b,lo:1n};
  else if(b.hi===0n)b={...b,hi:-1n};
  if(fixed(a)&&fixed(b))return singleton(op==='/'?a.lo/b.lo:a.lo%b.lo);
  if(op==='%'){
   // A truncated remainder lies between zero and its dividend and is
   // smaller than its divisor. Either bound may be missing.
   let lo=low(a.lo,0n),hi=high(a.hi,0n);
   if(b.lo!==null&&b.hi!==null){
    const m=high(abs(b.lo),abs(b.hi))-1n;
    lo=lo===null?-m:high(lo,-m);hi=hi===null?m:low(hi,m);
   }
   return Z(lo,hi);
  }
  // The quotient of a nonnegative value by a positive one is largest for the smallest divisor.
  if(a.lo!==null&&a.lo>=0n&&b.lo!==null&&b.lo>0n&&!fixed(b))return Z(b.hi===null?0n:a.lo/b.hi,a.hi===null?null:a.hi/b.lo);
  if(op==='/'&&fixed(b)){
   const q=x=>x===null?null:x/b.lo;
   const nz=a.nz&&abs(b.lo)===1n;
   return b.lo>0n?Z(q(a.lo),q(a.hi),nz):Z(q(a.hi),q(a.lo),nz);
  }
  if(a.lo!==null&&a.hi!==null){
   if(b.lo!==null&&b.hi!==null&&(b.lo>0n||b.hi<0n)){   // the ends of both ranges, and zero, bound the quotient
    const qs=[a.lo/b.lo,a.lo/b.hi,a.hi/b.lo,a.hi/b.hi];if(a.lo<=0n&&a.hi>=0n)qs.push(0n);return Z(qs.reduce(low),qs.reduce(high));
   }
   const m=high(abs(a.lo),abs(a.hi));return Z(-m,m);
  }
  return Z();
 }
 if(op==='min')return Z(low(a.lo,b.lo),a.hi===null?b.hi:b.hi===null?a.hi:low(a.hi,b.hi),a.nz&&b.nz);
 if(op==='max')return Z(a.lo===null?b.lo:b.lo===null?a.lo:high(a.lo,b.lo),high(a.hi,b.hi),a.nz&&b.nz);
 return {t:'bool',errs:[]};
}
function summary(v){
 const bits=n=>n===0n?0:n.toString(2).length;
 const {lo,hi}=v;
 const k=lo===null||hi===null?null:lo>=0n?Math.max(1,bits(hi)):1+Math.max(bits(~lo),hi>0n?bits(hi):0);
 return {lo:lo?.toString()??null,hi:hi?.toString()??null,nonzero:v.nz,bits:k};
}
const variable = (e,name) => e?.k==='name' && e.name===name;
const literal = (e,v) => e?.k==='num' && e.v===v;
const binary = (e,op) => e?.k==='binary' && e.op===op;
function tier(f){
  const ps=f.params;
  if(f.mode!=='finite'||f.maybe||f.unit||f.resources)return false;
  if(!(!f.nonzero && !f.domain && f.body.length===4 && ps.length===4))return false;
  if(!(ps.every((p,i)=>p.type==='int'&&!p.nonzero&&!p.domain&&p.ceiling===undefined&&p.floor===(i===1?1n:0n))))return false;
  const [n,w,b,s]=ps.map(p=>p.name);
  const [sum,index,loop,ret]=f.body;
  if(!([sum,index].every(st=>st.k==='var'&&literal(st.e,0n)&&!st.nonzero&&!st.domain)))return false;
  if(!(loop.k==='while'&&binary(loop.e,'<')&&variable(loop.e.a,index.name)&&variable(loop.e.b,n)&&loop.body.length===2))return false;
  const [acc,inc]=loop.body;
  if(!(inc.k==='set'&&inc.name===index.name&&binary(inc.e,'+')&&variable(inc.e.a,index.name)&&literal(inc.e.b,1n)))return false;
  if(!(acc.k==='set'&&acc.name===sum.name&&binary(acc.e,'+')&&variable(acc.e.a,sum.name)))return false;
  const fee=acc.e.b;
  if(!(binary(fee,'+')&&variable(fee.a,b)&&binary(fee.b,'*')&&variable(fee.b.a,s)))return false;
  const band=fee.b.b;
  if(!(binary(band,'/')&&variable(band.a,index.name)&&variable(band.b,w)))return false;
  if(!(ret.k==='return'&&variable(ret.e,sum.name)))return false;
  return true;
}
function optimizeTier(f){
 if(!f.priceSpec||!tier(f))return;
 const line=f.body[2].line;
 const [n,w,b,s]=f.params.map(p=>({k:'name',name:p.name,line}));
 const op=(op,a,b)=>({k:'binary',op,a,b,line});
 // q⋅(n+r−w) is even and nonnegative. All operations on source int
 // values remain exact. Any narrower backend must prove its own fit.
 const q=op('/',n,w),r=op('%',n,w);
 const weighted=op('/',op('*',q,op('-',op('+',n,r),w)),{k:'num',v:2n,line});
 f.body=[{k:'return',line,e:op('+',op('*',n,b),op('*',s,weighted))}];
 f.proofs.push('Optimization · Collapse the verified tier sum into one quotient and remainder pair.');
}
/* The same question is asked many times: once to see whether a function halts and once more
   without that hope, and again for every range that smart.js tries in another function. An
   analysis is a matter of what it reads and nothing else, so its answers are kept.

   It reads the body, some facts about the function, and some about the functions it calls.
   print writes all of that down as text. Two trees with the same text are the same tree, node
   for node, so an answer about a node of one is the answer about the node of the other that was
   met at the same moment. If an analysis reads anything that is not in the text, its answers
   are not kept. For a function that calls itself, its own promises are part of the text. */
const Again=(()=>{
 const store=new Map(),counts={made:0,again:0,strange:0};
 const mine=['name','type','fields','params','requires','assertions','domain','nonzero','floor','ceiling','exact','cells','declaration','hinted','risk','effort','brief','shares','only','step','unfloored','unwaned','pact','unpacted','begun','gives','line'];
 const theirs=['pacts','name','type','fields','params','requires','assertions','output','outputs','claim','zones','service'];
 function print(root){
  const at=new Map(),nodes=[],text=[];let odd=false;
  (function go(x){
   if(typeof x==='bigint')text.push(x+'n');
   else if(typeof x==='string')text.push(JSON.stringify(x));
   else if(typeof x==='function'||typeof x==='symbol')odd=true;
   else if(!x||typeof x!=='object')text.push(String(x));
   else if(at.has(x))text.push('#'+at.get(x));
   else{
    at.set(x,nodes.length);nodes.push(x);
    if(Array.isArray(x)){text.push('[');for(const y of x)go(y);text.push(']')}
    else if(x instanceof Map||x instanceof Set){text.push('<');for(const y of x)go(y);text.push('>')}
    else{text.push('{');for(const k of Object.keys(x)){text.push(JSON.stringify(k));go(x[k])}text.push('}')}
   }
  })(root);
  return {text:odd?null:text.join(' '),at,nodes};
 }
 const pick=(x,names)=>{const out={};for(const k of names)if(k in x)out[k]=x[k];return out};
 // spans: a map that the analysis fills. ask(fn, output, spans) is the analysis.
 function again(kind,fn,body,output,spans,ask,more){
  const fresh=()=>ask(fn,output,spans);
  if(fn.probe||fn.pace)return fresh();
  const names=new Set();any([body,fn.requires,fn.assertions],x=>{if(x.k==='call')names.add(x.name);return false});
  const seen=new Map();for(const n of names){const f=output(n);seen.set(n,f&&pick(f,theirs))}
  const own=pick(fn,mine),p=print([kind,!!spans,fn.mode==='forever',own,body,[...seen],more]);
  if(!p.text)return fresh();
  let old=store.get(p.text);
  if(!old){
   // Reading something else is allowed, and then the answer is for this time only.
   const watch=(x,all,names)=>new Proxy(x,{get(t,k){if(typeof k==='string'&&!names.includes(k)&&k!=='mode'&&k!=='spans'){old.strange=true;store.delete(p.text);return all[k]}return t[k]}});
   old={nodes:p.nodes,at:p.at,spans:spans&&new Map(),strange:false};counts.made++;
   const shown=new Map();for(const [n,f] of seen){
    const real=output(n);
    // A function that is asked for its promises changes what it assumes of its own calls.
    if(f&&kind==='promises'&&n===fn.name)Object.defineProperty(f,'assertions',{get:()=>real.assertions});
    shown.set(n,f&&watch(f,real,theirs));
   }
   // The declared modes are read as well, but only one of them matters.
   const view=watch({...own,mode:fn.mode==='forever'?'forever':'finite',...kind!=='walk'&&spans?{spans:old.spans}:{}},fn,[...mine,'probe','pace']);
   old.r=ask(view,n=>shown.has(n)?shown.get(n):(old.strange=true,output(n)),old.spans);
   if(!old.strange){if(store.size>=48)store.delete(store.keys().next().value);store.set(p.text,old)}else counts.strange++;
   if(spans)for(const [k,x] of old.spans)spans.set(k,kind!=='walk'?[...x]:x);
   return old.r;
  }
  counts.again++;store.delete(p.text);store.set(p.text,old);
  if(spans)for(const [k,x] of old.spans)spans.set(k,kind!=='walk'?[...x]:x);
  if(!old.r)return old.r;
  const met=new Map(),to=x=>{const i=p.at.get(x);return i===undefined?met.get(x)||x:old.nodes[i]},view_=r=>r&&seen_(to,{...r});
  if(kind!=='promises')return view_(old.r);
  // What was promised is written with nodes of the function.
  const made=new Map(),back=x=>{if(!x||typeof x!=='object')return x;const i=old.at.get(x);if(i!==undefined)return p.nodes[i];if(made.has(x))return made.get(x);const y=Array.isArray(x)?x.map(back):Object.fromEntries(Object.entries(x).map(([k,z])=>[k,back(z)]));met.set(y,x);made.set(x,y);return y};
  return {left:old.r.left.map(back),last:view_(old.r.last)};
 }
 function seen_(to,r){
  const own={...r};
  for(const k of ['fits','room','safe','stops','holds','idle'])if(r[k])r[k]=x=>own[k](to(x));
  // These are only asked about some inputs, and those are always looked at again.
  for(const k of ['why','sites','first'])delete r[k];
  return r;
 }
 return {again,counts};
})();
// options.probe asks whether the entry halts. It keeps every safety check, but
// a loop without a proof is noted instead of refused. See halt.js.
// now: the choices made so far. See compile below.
function build(source,options,now){
 const dry=options.dry??tamed(source),fns=parse(source,now.modes,options.prove,options.entry,dry),defs=new Map();now.fns=fns;
 if(options.probe){
  const main=fns.at(-1);
  const probe={given:[],ghosts:[],open:[],...options.probe};
  probe.cell=probe.ghosts.length?[]:probe.given.map(g=>g.e);
  Object.assign(main,{declared:main.claim,mode:'finite',modifier:null,service:false,probe});
 }else if(options.risk){   // ask only which operations are safe
  const main=fns.at(-1),mode=now.modes.get(main.id)||'finite';
  Object.assign(main,{modifier:null,claim:'mayhalt',mode,service:mode!=='finite'});
 }
 /* A halt function needs a proof for every function it calls. A mayhalt def that
    the quick rules left open is read again, and the halting machine is asked. */
 const wants=fn=>!fn.probe&&(fn.claim==='halt'||now.wanted.has(fn.id));
 const want=f=>{if(f.claim==='mayhalt'&&!now.wanted.has(f.id)&&options.machine!==false&&!options.trust&&!(options.prove===false&&f.modifier)){now.wanted.add(f.id);now.modes.delete(f.id);throw now}};
 const unproved=(f,line)=>fail('Unbounded',line,f.claim==='nohalt'?f.name+' never halts, so a function that calls it may not halt.':['somehalt','splithalt'].includes(f.claim)?f.name+' does not promise to halt for every input, and a halt function may only call functions that do.':f.name+' has no halting proof. Declare it with halt def to see what is missing.');
 Rec.lower(fns,fail,options.entry!==undefined);
 Sug.mark(fns,fail,true);Sug.moves(fns);
 // For an analysis, a call to a nohalt function is an endless loop, once its arguments are checked.
 const endless=body=>body.flatMap(s=>{
  for(const k of ['body','yes','no'])if(Array.isArray(s[k]))s[k]=endless(s[k]);
  if(s.arms)for(const a of s.arms)if(Array.isArray(a.body))a.body=endless(a.body);
  const f=s.k==='return'&&s.e?.k==='call'&&defs.get(s.e.name);
  if(!f||f.claim!=='nohalt'||f.requires.length||f.params.length!==s.e.args.length||f.params.some(p=>p.type!=='int'))return [s];
  now.endless.set(s.line,f.name);
  return [...f.params.map((p,i)=>({...p,k:'let',line:s.line,name:f.name+'('+p.name+')',original:p.original||p.name,e:s.e.args[i]})),{k:'forever',line:s.line,body:[]}];
 });
 for(const fn of fns){
  now.at=fn.id;
  // Lists: first the rules that need no checks at all, then arrays and the full prover.
  if(Vec.holds(fn.body)){
   Vec.puts(fn.body);
   const trial={...fn,body:structuredClone(fn.body)};let early=null;
   if(any(fn.body,s=>s.k==='unpack'||s.k==='vec'&&(s.cap||s.cells||s.wide||s.op==='open')))early={};else try{Vec.lower(trial,fail)}catch(e){if(!e?.diagnostic||['Immutable','Name','Duplicate','Escape'].includes(e.code))throw e;early=e}
   if(early)Vec.arrays(fn,fail);
  }
  guarded(fn);
  // Number the divisions and indexes. To ask about them, the function is rewritten.
  fn.sites=Fault.survey(fn,name=>defs.get(name));fn.hazards=new Map();fn.strict=now.strict.has(fn.id);
  fn.deepest=selfish(fn.body,fn.name);
  fn.risky=!!options.risk&&fn===fns.at(-1);
  if(now.pact.has(fn.id))fn.pact=[...now.pact.get(fn.id)].filter(([,k])=>k<Infinity);
  if(fn.probe){
   let goal=fn.probe.fault;
   if(goal?.sure){
    if(!fn.deepest||opening(source,fn).mode!=='finite'||fn.probe.ghosts?.length)fail('Unsupported',fn.line,'Induction needs a function that calls itself and is known to end.');
    goal={...goal,sure:fn.probe.given.map(g=>g.e)};
   }
   if(goal)try{Fault.aim(fn,goal)}
   catch(e){if(!(e instanceof Fault.Beyond))throw e;fail('Unsupported',fn.line,'The machine has no method for this shape.')}
  }
  if(fn.probe){now.endless=fn.probe.endless=new Map();fn.body=sized(fn.params,endless(fn.body))}
  if(defs.has(fn.name))fail('Duplicate',fn.line,'Function name already used.');
  Vec.lower(fn,fail);
  Cells.lower(fn,fail);
  const written=fn.decreases&&!fn.probe?structuredClone(fn.body).filter(s=>!['require','ensure'].includes(s.k)):null;
  fn.leans=new Map();fn.loose=now.apart.has(fn.id);
  Term.prepare(fn,fail,options.optimize!==false);
  if(fn.exactSteps)fn.proofs.push(...fn.exactSteps);
  if(fn.vectors)fn.proofs.push('Lists · '+fn.vectors.peak+' element slots and '+fn.vectors.lengthCounters+' length counters.');
  const env=new Map(),locals=new Map(),returns=[],failures=new Set();let hopeful;
  // What smart.js wants to know: the tighter of the two ranges for each number.
  const limits=fn=>{
   if(!followed())return;
   for(const [key,b] of more){const a=fn.spans.get(key)||[null,null];fn.spans.set(key,[a[0]===null||b.lo!==null&&b.lo>a[0]?b.lo:a[0],a[1]===null||b.hi!==null&&b.hi<a[1]?b.hi:a[1]])}
  };
  function bind(map,p,v,mutable=false){
   if(map.has(p.name))fail('Duplicate',p.line||fn.line,'Name already in use.');
   map.set(p.name,{v,p,mutable});
  }
  const read=(map,e)=>{
   if(!map.has(e.name))fail('Name',e.line,'Unknown name '+e.name+'.');
   return map.get(e.name);
  };
  for(const p of fn.params)bind(env,p,decl(p),!!p.changed);
  for(const s of fn.requires)refine(s.e,env,true);
  // Relations are worked out once, and only if an interval rule falls short.
  const whole=fn.body;let relations=null,steps;
  // The ranges, followed once. more: what each place can hold, noted on the way if somebody asks.
  const more=new Map(),followed=()=>steps===undefined?steps=Again.again('walk',fn,whole,defined,options.spans?more:undefined,(fn,output,spans)=>Steps.walk(fn,whole,decl,output,math,spans)):steps;
  const defined=name=>defs.get(name)||(name===fn.name&&(fn.service||fn.probe?.kept)?self:undefined);
  let proved=null;
  const promise=()=>{const known=options.promised?.get(fn.name),{left,last}=Again.again('promises',fn,whole,defined,fn.spans,(fn,output)=>Rel.promises(fn,whole,decl,output,self,known),[self.assertions,known]);fn.promised=left;proved=last;self.assertions=[...self.assertions,...left]};
  const related=()=>{
   if(!relations){
    // A call whose arguments come from another call needs to know something about the result.
    if(defined(fn.name))promise();
    relations=proved||Again.again('relations',fn,whole,defined,fn.spans,(fn,output)=>Rel.analyze(fn,whole,decl,output));fn.took=relations.step;
    if(!fn.probe){
     // Two methods, each sound by itself. What one of them proves is proved.
     const r=relations,also=name=>x=>r[name](x)||!!followed()?.[name](x);
     relations={...r};for(const name of ['fits','safe','holds','idle'])relations[name]=also(name);
    }
   }
   return relations;
  };
  // A call to itself may be assumed to keep the declared ranges and the ensure clauses, since every return must prove them.
  const self={...fn,output:fn.fields?{t:'record',errs:[]}:decl(fn),outputs:fn.fields?.map(decl),assertions:fn.assertions,failures:now.failures.get(fn.id)||[]};
  if(fn.probe)self.requires=[];   // the case being examined is not a requirement
  // The whole program was found safe before the machine looks at a part of its inputs.
  // For local index proofs with an outer loop and an inner traversal,
  // try the existing range interpreter with a widened loop head first.
  // Failure to prove safety falls back to the ordinary proof sequence.
  // The existing abstract interpreter joins loop heads and widens mutations.
  // It returns true only for proven operations. Unknowns still go to Rel.
  let quickWalk;
  const earlyProof=(kind,e)=>{
   if(fn.deep||fn.probe||fn.service||fn.spans||relations||fn.pact||
      !whole.some(s=>s.k==='while'||s.k==='for'))return false;
   if(quickWalk===undefined)quickWalk=Steps.walk(fn,whole,decl,defined,math,undefined,true)??null;
   return quickWalk?.[kind](e)===true;
  };
  const safe=e=>(e.k==='index'&&earlyProof('safe',e))||related().safe(e)||!!fn.probe&&(!!fn.probe.under||fn.probe.given.length>0);
  /* An operation that the ordinary checks cannot prove safe. The last to be asked is
     the machine in safety.js. If it has no proof either, the program is refused. */
  const plain=(a,line)=>{
   /* The machine answers for the numbered operations of this function and for nothing
      else. In its rewritten form, each operation comes after a test for its bad case. */
   if(!a.errs.length||a.at?.site===undefined&&!(a.at&&fn.probe?.fault))return strict(a,line);
   if(!fn.risky&&!fn.probe?.fault&&!cleared())refuse(a,line);
   // Rewriting recursion as a loop may compute other values than the calls do.
   if(!fn.strict&&fn.deepest){now.strict.add(fn.id);throw now}
   if(a.at.site!==undefined&&!fn.hazards.has(a.at.site))fn.hazards.set(a.at.site,{errs:a.errs,line:a.at.line});
   a.at.check=true;
   return {...a,errs:[],at:undefined};
  };
  /* The same for a value that has to fit. at is the list of its checks, or the
     requirement of a call. A check without a number is never left open. */
  const open=(at,missing,line,target)=>{
   if(fn.probe?.fault)return true;   // each open check has its test before it
   const list=(at||[]).filter(c=>missing[c.k]);
   // The limit can come from a requirement, also when the type has one on the same side.
   const need=(at||[]).find(c=>c.k==='need');if(need&&!list.includes(need))list.push(need);
   for(const k of ['over','under','zero'])if(missing[k]&&!need&&!list.some(c=>c.k===k&&(k==='zero'||(k==='over'?c.limit<=target.hi:c.limit>=target.lo))))return false;
   if(!list.length)return false;
   if(!fn.risky&&!cleared()){fn.told=happens();return false}
   if(!fn.strict&&fn.deepest){now.strict.add(fn.id);throw now}
   for(const c of list){c.check=true;if(!fn.hazards.has(c.n))fn.hazards.set(c.n,{errs:[c.k],line})}
   return true;
  };
  /* A function that calls itself appends to a list of its caller, or takes from it, and nothing
     proves that there is room. Then try what it could ask of its callers, one after the other. */
  const asks=list=>{
   if(!list||fn===fns.at(-1)||fn.probe||!fn.deepest||!Rel.lists(fn,whole).some(x=>x.list===list))return;
   const mine=now.pact.get(fn.id)||new Map(),k=mine.has(list)?mine.get(list)+1:0;if(k===Infinity)return;
   const more=k<Rel.rooms(fn,whole,defined).length,key=fn.id+' '+list;
   // Nothing else would do for the caller either. So back to the first that did here, for good.
   if(!more&&now.fell.has(key)&&!now.firm.has(key)){now.firm.add(key);now.pact.set(fn.id,mine.set(list,now.fell.get(key)));throw now}
   now.pact.set(fn.id,mine.set(list,more?k:Infinity));throw now;
  };
  // A counter of the caller that goes up here: is there room up to the limit of its type?
  const counts=(s,a)=>{if(s.into){const [lo,hi]=s.domain;if(hi!==null&&(a.hi===null||a.hi>hi))asks(Rel.counter(s.into.name,s.into.place,1n));if(lo!==null&&(a.lo===null||a.lo<lo))asks(Rel.counter(s.into.name,s.into.place,-1n))}return false};
  const inside=(a,p,line,proved,at)=>{try{return within(a,p,line,proved,at,open)}catch(e){if(fn.told&&['Range','Nonzero'].includes(e?.code))e.message+=fn.told;throw e}};
  const happens=()=>{const r=ask(source,fn.name,options),x=r&&(r.unsafe||[]).find(x=>!x.bare&&x.example);if(!x)return '';if(x.when==='always')return ' This happens for every input.';
   // A long array is shown by its first elements.
   const short=t=>t.replace(/\[(?:[^\[\],]+, ){12,}[^\[\],]+\]/g,a=>{const xs=a.slice(1,-1).split(', ');return '['+xs.slice(0,6).join(', ')+', and '+(xs.length-6)+' more]'}),when=Sug.plainly(short(x.when));
   return (when.length>140?' This happens':' This happens when '+when+',')+' for example in '+short(x.example)+'.'};
  // It fits, or no possible run comes here.
  const holds=s=>related().fits(s)||related().idle(s);
  const cleared=()=>{const r=ask(source,fn.name,options);return !!r&&r.verdict==='safe'&&r.exact};
  const refuse=(a,line)=>{
   try{strict(a,line)}catch(e){e.message+=happens();throw e}
  };
  // Does a wrapping number leave its type here? tamed asks, and drops the wrapping if it never does.
  fn.calm=new Map();fn.step=options.promised?.get(fn.name+' took');if(options.dry)fn.effort=60000;
  // Walk the left spine explicitly so flat arithmetic stays in source order
  // without consuming several host frames per operand. Keep ?? lazy.
  function expr(e,map){
   if(e.k==='binary'&&e.op!=='??'&&e.a.k==='binary'){
    const path=[];
    while(e.k==='binary'&&e.op!=='??'){path.push(e);e=e.a}
    let v=expr(e,map);
    while(path.length){
     const node=path.pop();
     v=remember(node,compute(node,map,v));
    }
    return v;
   }
   return remember(e,compute(e,map));
  }
  function remember(e,v){
   if(e.within&&options.dry&&v.t==='int')fn.calm.set(e.within.id,(fn.calm.get(e.within.id)??true)&&(v.lo!==null&&v.lo>=e.within.lo&&v.hi!==null&&v.hi<=e.within.hi||related().fits(e)));
   return v;
  }
  function compute(e,map,left){
   const {k,line,name,op}=e;
   const val=x=>plain(expr(x,map),line),num=x=>numeric(val(x),line);
   if(k==='num')return singleton(e.v);
   if(k==='name')return read(map,e).v;
   if(k==='logic'){
    const bool=(e,map)=>{if(plain(expr(e,map),line).t!=='bool')fail('TypeMismatch',line,'Join comparisons with '+op+'.')};
    bool(e.a,map);
    // The right side runs only if the left side did not settle the answer.
    const rest=new Map(map);refine(e.a,rest,op==='and');bool(e.b,rest);
    return {t:'bool',errs:[]};
   }
   if(k==='binary'){
    if(op==='??')fail('Unhandled',line,'Use an explicit error branch.');
    const a=left===undefined?num(e.a):numeric(plain(left,line),line);let b=num(e.b);
    if((op==='/'||op==='%')&&!b.nz&&!fixed(b)&&safe(e))b={...b,nz:true};
    if(e.a.k==='name'&&e.b.k==='name'&&e.a.name===e.b.name){
     if(op==='-')return singleton(0n);
     if(op==='*'){
      const product=math(a,b,op,line);
      const minimum=a.nz?1n:0n;
      return Z(product.lo===null?minimum:high(minimum,product.lo),product.hi,a.nz);
     }
    }
    // The machine can say that no run gets here, or that the divisor is always zero.
    if((op==='/'||op==='%')&&fixed(b)&&!b.lo&&(fn.risky||fn.probe?.fault||cleared()))return unsafe(Z(),'DivideByZero',e);
    if(e.turn!==undefined&&a.lo!==null&&a.hi!==null&&a.lo>=e.turn&&a.hi<e.turn+b.lo)return Z(a.lo-e.turn,a.hi-e.turn);   // no wrap here
    const out=math(a,b,op,line);if(out.errs.length)out.at=e;
    if((op==='/'||op==='%')&&!out.errs.length&&e.turn===undefined){
     const proof='Line '+line+' · '+(b.lo!==null&&b.lo>0n?'The divisor is at least '+b.lo+'.':b.hi!==null&&b.hi<0n?'The divisor is at most '+b.hi+'.':'The divisor excludes zero.');
     fn.proofs.push(proof);
    }
    return out;
   }
   if(k==='prop'){
    if(!fn.maybe)fail('TypeMismatch',line,'Propagation requires a Result return type.');
    const a=expr(e.a,map);
    // What a call to itself may return is known only after a first look at the whole function.
    if(!a.errs.length&&e.auto){(fn.bare??=[]).push(e);return a}
    if(e.auto)e.auto.used=true;
    if(!a.errs.length){if(e.a.k==='call'&&e.a.name===fn.name)hopeful??=line;else fail('TypeMismatch',line,'No error to propagate.')}
    a.errs.forEach(tag=>failures.add(tag));
    return {...a,errs:[]};
   }
   // The first elements of an array: a list on its way into a function.
   if(k==='part'){const {exact,...a}=read(map,e).v;num({k:'name',name:e.top,line});return a}
   if(k==='index'){
    const a=read(map,e).v,i=num(e.index);
    if(a.cap===undefined&&e.best)fail('Arity',line,'Give '+e.best+' two numbers or an array.');
    if(a.cap===undefined)fail('TypeMismatch',line,'Expected a collection.');
    const v=a.t.startsWith('text')?Z(0n,255n):a.cells?Z(...a.cells):Z();
    if(i.hi!==null&&i.hi<0n||i.lo!==null&&a.cap!==null&&i.lo>=a.cap){
     if(safe(e))return v;   // no run gets here
     if(fn.risky||fn.probe?.fault||cleared())return unsafe(v,'OutOfBounds',e);
     fail('OutOfBounds',line,'Index is outside every allowed input.');
    }
    if(e.top){   // a list: only the elements below its length
     const n=read(map,{name:e.top,line}).v;
     if(i.lo!==null&&i.lo>=0n&&i.hi!==null&&n.lo!==null&&i.hi<n.lo||safe(e)){fn.proofs.push('Line '+line+' · The index is nonnegative and below the length of '+name+'.');return v}
     return unsafe(v,'OutOfBounds',e);
    }
    // The columns of one record array share a length, which is required on entry and proved at calls.
    const inside=i.upperOf===read(map,e.like?{...e,name:e.like}:e).p||(a.exact&&i.hi!==null&&i.hi<a.cap);
    if(inside&&(i.lo!==null&&i.lo>=0n||gapNonnegative(e.index,map))||safe(e)){
     fn.proofs.push('Line '+line+' · The index is nonnegative and below the length of '+name+'.');
     return v;
    }
    return unsafe(v,'OutOfBounds',e);
   }
   if(k==='call'){
    function arity(n){if(e.args.length!==n)fail('Arity',line,'Expected '+n+' arguments.')}
    if(name==='error'){
     arity(1);const arg=e.args[0];if(arg.k==='name')arg.name=canonical(arg.name);
     if(arg.k!=='name'||!sourceError(arg.name))fail('UnknownError',line,'Expected a known failure name.');
     return {...unsafe(Z(),arg.name),never:true};
    }
    if(name==='finite_int'){
     arity(1);const tags=FP.check(e.args[0],a=>val(a).t,fail);
     fn.usesFinite=true;
     return Z(null,null,false,tags.map(canonical));
    }
    if(Object.hasOwn(streams,name)){
     arity(name==='read_byte'?0:1);
     if(name==='write_int')num(e.args[0]);
     fn.externalIO=true;
     return name==='read_byte'?Z(0n,255n,false,streams[name]):Z(null,null,false,streams[name]);
    }
    if(Object.hasOwn(IO.ops,name)){
     const op=IO.ops[name];arity(op.args.length);
     op.args.forEach((t,i)=>{
      const v=val(e.args[i]);
      if(t==='int'?v.t!=='int':!v.t.startsWith('text'))fail('TypeMismatch',line,'Expected '+t+' for argument '+(i+1)+'.');
     });
     if(op.io)fn.externalIO=true;
     if(name==='read_file')return {t:'text',cap:BigInt(IO.maxBytes),errs:op.errors.map(canonical)};
     return Z(null,null,false,op.errors.map(canonical));
    }
    if(['min','max'].includes(name)){
     arity(2);const [x,y]=e.args,a=num(x),r=math(a,num(y),name,line);
     // max(x, 0 - x) is the magnitude of x.
     return name==='max'&&x.k==='name'&&y.k==='binary'&&y.op==='-'&&y.a.k==='num'&&!y.a.v&&y.b.k==='name'&&y.b.name===x.name?Z(high(r.lo??0n,a.nz?1n:0n),r.hi,a.nz):r;
    }
    if(['bits','sbits'].includes(name)){arity(1);num(e.args[0]);return Z(1n,null)}
    if(['len','parse_int'].includes(name)){
     arity(1);const a=val(e.args[0]);
     if(a.cap===undefined)fail('TypeMismatch',line,'Expected a collection.');
     if(name==='len')return Z(a.exact?a.cap:0n,a.cap);
     if(!a.t.startsWith('text'))fail('TypeMismatch',line,'Expected decimal text.');
     return unsafe(Z(),'NumberFormat');
    }
    if(name===fn.name){
     if(!fn.service&&!fn.probe?.kept)fail('Unbounded',line,'Supply a stopping case with a decreasing distance.');
     fn.deep=true;
    }
    const f=name===fn.name?self:defs.get(name);
    if(f?.service&&!fn.service){
     // Only an analysis reads this. Any other finite function is refused here.
     if(!fn.probe){if(wants(fn))want(f);unproved(f,line)}
     fn.probe.calls=[...new Set([...fn.probe.calls||[],name])];
     // For which arguments is the answer known?
     f.zones??=zones(source,f);
    }
    if(f?.service&&f!==self)fn.leans.set(name,line);
    if(!f)fail('Name',line,'Declare '+name+' before using it.');
    arity(f.params.length);
    const need=e.need?[e.need]:[];
    f.params.forEach((p,i)=>inside(val(e.args[i]),p,line,()=>earlyProof('fits',e.args[i])||related().fits(e.args[i]),[...e.fits?.[i]||[],...need]));
    lends(e,f,map);
    // Room that the function asks for (see rooms in relations.js).
    if(f.pacts?.some(j=>j.pre)&&f!==self&&!related().room(e)){
     for(const j of f.pacts)if(j.pre)asks(j.how==='cell'?Rel.counter(e.args[j.from].name,j.place,j.sign):e.args[j.of_].name);
     // Perhaps it can ask for something else that is here: k places, and not n.
     for(const j of f.pacts)if(j.pre&&!fn.probe){
      const key=f.id+' '+j.list,mine=now.pact.get(f.id);if(now.firm.has(key)||!Number.isFinite(mine?.get(j.list)))continue;
      if(!now.fell.has(key))now.fell.set(key,mine.get(j.list));
      mine.set(j.list,mine.get(j.list)+1);throw now;
     }
     const j=f.pacts.find(j=>j.pre),a=e.args[j.of_].name;
     if(j.how==='cell')fail('Range',line,'Cannot establish the range of '+a+'['+j.place+'] in '+name+'. It may '+(j.sign>0n?'go above '+j.cap:'fall below '+-j.cap)+' there.');
     fail('Capacity',line,name+' appends to '+a+', and '+(j.kind.at!==undefined?'needs a free place there for each element of '+(e.args[j.kind.at].name||f.params[j.kind.at].name)+' that is not marked yet':'there may be no room for that')+'. Give '+a+' more room, or check its length before the append.');
    }
    if(f.requires.length&&!related().fits(e)&&!open(need,{need:true},line))fail('Range',line,'Cannot establish the input requirements of '+name+' at line '+f.requires[0].line+'.'+(fn.told||''));
    if(f.claim==='nohalt')return {...Z(),never:true};
    if(f.fields)return {t:'record',errs:[]};
    // The error of a Result is the caller's to handle. The machine never answers for it.
    return f.maybe?{...f.output,errs:f.failures,at:undefined,from:name}:{...f.output,at:undefined,from:undefined};
   }
   if(k==='any')return Z();
   fail('Unsupported',line,'Expression unavailable.');
  }
  // The arrays that a call may change.
  function lends(e,f,map){
   for(const i of e.changes||[]){
    const x=read(map,e.args[i]),p=f.params[i],of=p.cells?.domain,own=x.v.cells;
    if(!x.mutable)fail('Immutable',e.line,e.name+' changes '+e.args[i].name+', and '+e.args[i].name+' is read-only.');
    // What the function puts into the array has to fit there. One that only moves elements puts nothing new.
    if(own&&!p.keeps&&!(of&&of[0]>=own[0]&&of[1]<=own[1]))fail('TypeMismatch',e.line,e.name+' may put '+(of?'numbers from '+of[0]+' to '+of[1]:'any int')+' into '+e.args[i].name+', whose elements go from '+own[0]+' to '+own[1]+'. Give '+p.name+' of '+e.name+' the same type of elements.');
   }
  }
  // Only exact sums of integer leaves participate. An unknown endpoint
  // rejects the shortcut. No fact crosses a write, a join or a scope exit.
  function sumBound(t,map,side){
   if(t.k==='num')return t.v;
   if(t.k==='name'){
    const x=map.get(t.name)?.v;
    return x?.t==='int'&&typeof x[side]==='bigint'?x[side]:null;
   }
   if(t.k==='binary' && t.op==='+'){
    const l=sumBound(t.a,map,side),r=sumBound(t.b,map,side);
    return l===null||r===null?null:l+r;
   }
   return null;
  }
  function restrictSum(t,hi,map){
   if(t.k==='name'&&map.get(t.name)?.v.t==='int'){
    refine({k:'binary',op:'<=',a:t,b:{k:'num',v:hi}},map,true);
   }else if(t.k==='binary'&&t.op==='+'){
    const a=sumBound(t.a,map,'lo'),b=sumBound(t.b,map,'lo');
    if(b!==null)restrictSum(t.a,hi-b,map);
    if(a!==null)restrictSum(t.b,hi-a,map);
   }
  }
  const gaps=[];
  function recordGap(t,body,map){
   if(t.k==='logic'&&t.op==='and'){recordGap(t.a,body,map);recordGap(t.b,body,map);return}
   if(t.k!=='binary'||!['>=','>'].includes(t.op)||t.a.k!=='name')return;
   const r=t.b;
   if(r.k!=='binary'||r.op!=='+'||r.a.k!=='name'||r.b.k!=='num')return;
   const x=t.a.name,y=r.a.name;
   if([x,y].some(k=>map.get(k)?.v.t!=='int'||Term.writes(body,k)))return;
   gaps.push([map.get(x).p,map.get(y).p,r.b.v+(t.op==='>'?1n:0n)]);
  }
  function gapNonnegative(t,map){
   if(!gaps.length||t.k!=='binary'||t.op!=='-'||t.b.k!=='num')return false;
   const p=t.a;
   return p.k==='binary'&&p.op==='-'&&p.a.k==='name'&&p.b.k==='name'&&gaps.some(
     ([x,y,d])=>d>=t.b.v&&x===map.get(p.a.name)?.p&&y===map.get(p.b.name)?.p);
  }
  function refine(test,map,yes){
   if(test.k==='logic'){
    const both=(test.op==='and')===yes;
    if(both){refine(test.a,map,yes);refine(test.b,map,yes);return}
    const a=new Map(map),b=new Map(map);
    refine(test.a,a,yes);refine(test.a,b,!yes);refine(test.b,b,yes);merge(map,[a,b]);return;
   }
   if(test.k!=='binary')return;
   let {a,b,op}=test;
   if(!yes)op=({'==':'!=','!=':'==','>':'<=','>=':'<','<':'>=','<=':'>'})[op];
   if(a.k==='binary'&&a.op==='+'&&(op==='<'||op==='<=')){
    const hi=sumBound(b,map,'hi');
    if(hi!==null)restrictSum(a,hi-(op==='<'?1n:0n),map);
   }
   if(a.k!=='name'){
    [a,b]=[b,a];op=({'==':'==','!=':'!=','>':'<','>=':'<=','<':'>','<=':'>='})[op];
   }
   if(a.k!=='name')return;
   const x=map.get(a.name),v=x.v,n=b.v;
   if(b.k==='call'&&b.name==='len'&&b.args[0].k==='name'&&op==='<'){
    map.set(a.name,{...x,v:{...v,upperOf:read(map,b.args[0]).p}});
    return;
   }
   // If x < y then x is below any known upper bound of y. The
   // symmetric lower bound follows from x > y. Restrict the implication
   // to unmodified integer parameters with a declared interval.
   if(b.k==='name' && v.t==='int'){
    const bound=map.get(b.name);
    if(bound&&!bound.mutable&&typeof bound.p?.domain?.[0]==='bigint'&&typeof bound.p.domain[1]==='bigint'&&bound.v.t==='int'){
     if(op==='<'||op==='<=')refine({k:'binary',a,b:{k:'num',v:bound.p.domain[1]},op},map,true);
     if(op==='>'||op==='>=')refine({k:'binary',a,b:{k:'num',v:bound.p.domain[0]},op},map,true);
    }
    return;
   }
   if(b.k!=='num')return;
   let lo=v.lo,hi=v.hi,nz=v.nz;
   if(op==='=='||(op==='!='&&n===0n)){
    if(op==='=='){lo=n;hi=n;nz=n!==0n}else nz=true;
   }else if(op==='>'||op==='>='){
    const a=n+(op==='>'?1n:0n);lo=lo===null?a:high(a,lo);
   }else if(op==='<'||op==='<='){
    const a=n-(op==='<'?1n:0n);hi=hi===null?a:low(a,hi);
   }
   if(lo===null||hi===null||lo<=hi)map.set(a.name,{...x,v:{...v,...Z(lo,hi,nz)}});
  }
  function merge(map,paths){
   if(!paths.length)return true;
   for(const [name,x] of map)if(x.v.t==='int')
    map.set(name,{...x,v:paths.map(p=>p.get(name).v).reduce(unite)});
   return false;
  }
  function track(p,v){locals.set(p,locals.has(p)?unite(locals.get(p),v):v)}
  function gridBound(s,map){
   const t=s.e;
   if(!s.grid||!s.bounds||t.k!=='binary'||t.a.k!=='name'||t.b.k!=='num')return false;
   const v=map.get(t.a.name)?.v;
   if(v?.t!=='int')return false;
   return t.op==='>='&&v.lo!=null&&v.lo>=t.b.v||t.op==='<'&&v.hi!=null&&v.hi<t.b.v;
  }
  function condition(s,map){
   if(plain(expr(s.e,map),s.line).t!=='bool')fail('TypeMismatch',s.line,'Expected a comparison.');
  }
  function block(stmts,map){
   let done=false;
   for(const s of stmts){
    const {k,line,e}=s;
    if(done&&s.implicit)continue;
    if(done)fail('Unreachable',line,'A prior statement cannot continue.');
    if(k==='if'){
     condition(s,map);
     // The check of a value that may not fit, made by sugar.js. Is it needed?
     if(s.auto){
      const v=read(map,s.e.a).v,far=s.auto.limit;
      if(s.auto.k==='empty'?v.lo!==null&&v.lo>=1n:s.auto.k==='over'?v.hi!==null&&v.hi<=far:v.lo!==null&&v.lo>=far)s.dead=true;else if(related().idle(s.yes[0]))s.dead=true;
      if(s.dead){(fn.needless??=new Set()).add(s.auto.n);refine(e,map,false);if(s.no.length)done=block(s.no,map);continue}
      s.auto.group.used=true;
     }
     // A value that never fits: the arm for a good value cannot run.
     if(s.auto&&s.no.length&&s.auto.k!=='empty'){
      const v=read(map,s.e.a).v,far=s.auto.limit;
      if(s.auto.k==='over'?v.lo!==null&&v.lo>far:v.hi!==null&&v.hi<far){s.no=[];done=block(s.yes,map);continue}
     }
     const a=new Map(map),b=new Map(map);refine(e,a,true);refine(e,b,false);
     const paths=[];
     const scope=gaps.length;
     recordGap(e,s.yes,a);
     if(!block(s.yes,a))paths.push(a);
     gaps.length=scope;
     if(!block(s.no,b))paths.push(b);
     done=merge(map,paths);
    }else if(k==='return'){
     if(e.k==='call'&&e.name===fn.name&&(fn.service||fn.probe?.kept)){
      if(e.args.length!==fn.params.length)fail('Arity',line,'Wrong argument count.');
      fn.params.forEach((p,i)=>inside(plain(expr(e.args[i],map),line),p,line,()=>earlyProof('fits',e.args[i])||related().fits(e.args[i]),[...e.fits?.[i]||[],...e.need?[e.need]:[]]));lends(e,self,map);
      done=true;continue;
     }
     if(fn.mode==='forever'&&!(e.k==='call'&&defs.get(e.name)?.claim==='nohalt'))fail('NotForever',line,'This return can end the function. A nohalt function never returns.');
     if(e.k==='record'){
      returns.push(e.args.map((x,i)=>{
       const f=fn.fields[i],v=inside(numeric(plain(expr(x,map),line),line),{...f,name:f.name},line,()=>related().fits(x),e.fits?.[i]);
       return {...v,errs:[]};
      }));
      done=true;continue;
     }
     const result=expr(e,map);
     // A named error exit must not silently grant permission to return
     // another unchecked failure. Explicit Result annotations keep their
     // existing semantics. Propagation with ? is checked in expr().
     if(!fn.maybe||(fn.explicitErrors&&!(e.k==='call'&&e.name==='error')))plain(result,line);
     if(!result.never&&result.t!==fn.type)fail('TypeMismatch',line,'The returned value must have type '+fn.type+'.');
     if(fn.maybe)result.errs.forEach(tag=>failures.add(tag));
     if(!result.never)returns.push({...inside(result,fn,line,()=>holds(s),s.fit),errs:[]});
     done=true;
    }else if(k==='let'||k==='var'||k==='set'){
     let a=plain(expr(e,map),line);
     if(a.t==='text'&&k==='let'&&!s.type){
      s.type='text';bind(map,s,a,false);continue;
     }
     numeric(a,line);
     if(k==='set'){
      const x=read(map,s);
      if(!x.mutable)fail('Immutable',line,'This binding is read-only.');
      a=inside(a,x.p,line,()=>holds(s),s.fit);map.set(s.name,{...x,v:a});track(x.p,a);
     }else{
      s.type='int';a=inside(a,s,line,()=>holds(s)||counts(s,a),s.fit);bind(map,s,a,k==='var');track(s,a);
     }
    }else if(k==='unpack'){
     plain(expr(e,map),line);const f=defs.get(e.name)||self;
     s.names.forEach((name,i)=>bind(map,{...f.fields[i],name,line},f.outputs[i]));
    }else if(k==='array'){
     numeric(plain(expr(e,map),line),line);bind(map,s,decl(s),true);
    }else if(k==='put'){
     const x=read(map,s);
     if(x.v.cap===undefined)fail('TypeMismatch',line,'Expected a collection.');
     if(!x.mutable)fail('Immutable',line,'Input slices are read-only.');
     numeric(plain(expr(e,map),line),line);plain(expr(s.at,map),line);
    }else if(k==='print'){if(e)numeric(plain(expr(e,map),line),line)}
    else if(k==='match'){
     const result=numeric(expr(e,map),line);
     const paths=[],tags=new Set();
     for(const arm of s.arms){
      if(tags.has('_')&&arm.tag!=='Ok')fail('Unreachable',arm.line,'Put the catch-all error arm last.');
      if(tags.has(arm.tag))fail('Duplicate',line,'Repeated match arm.');
      tags.add(arm.tag);
      const path=new Map(map);
      if(arm.tag==='Ok')bind(path,arm,{...result,errs:[]});
      if(!block(arm.body,path))paths.push(path);
     }
     const missing=tags.has('_')?[]:result.errs.filter(t=>!tags.has(t));
     if(tags.has('Ok')&&missing.length===1&&e.k==='call'&&(Object.hasOwn(IO.ops,e.name)||Object.hasOwn(streams,e.name))){
      const tag=missing[0],full=tag.endsWith('Error')?tag:tag+'Error';
      fail(tag,line,'Handle '+full+' from '+e.name+'. '+(IO.messages[full]||'The host stream may be unavailable.'));
     }
     if(!tags.has('Ok')||missing.length)
      fail('Unhandled',line,'Handle each possible outcome.'+(missing.length?' Missing '+missing.map(t=>t.endsWith('Error')?t:t+'Error').join(', ')+'.':''));
     done=merge(map,paths);
    }else if(['for','forever','while'].includes(k)){
     // A loop without a test can still end by a return inside it.
     if(k==='forever'&&fn.mode==='finite'&&!fn.probe&&related().stops(s))fn.proofs.push('Loop · Line '+line+'. It has no test of its own. Every trip that does not return lowers a bounded measure.');
     else if(k==='forever'&&fn.mode==='finite')fail('Unbounded',line,'This loop never ends. Declare the function with nohalt def if it runs forever.');
     let step=null;
     if(k==='forever')fn.loose=true;
     if(s.lowered&&fn.service)fn.rounds=true;
     if(k==='while'&&fn.mode!=='forever')try{step=Term.checkWhile(fn,s,map,fail,()=>related().stops(s))}
     catch(e){
      if(!fn.probe&&!fn.service||e?.code!=='Unbounded')throw e;
      // A written measure must hold up, whatever the function claims.
      if(s.decreases&&!fn.probe)throw {...e,final:true};
      fn.loose=true;fn.probe?.open.push({line:s.line,why:e.message});
     }
     for(const c of s.keeps||[])if(!related().holds(c))fail('Invariant',c.line,'No proof was found that this holds before the loop and after every trip.');
     const inner=new Map(map);
     // At a loop head only the declared invariants survive for cells the
     // body can write. Every other cell still holds its value from entry.
     for(const [name,x] of inner)if(x.mutable&&Term.writes(s.body,name)){
      const v=decl(x.p);
      if(step?.id===name){
       if(step.shrink){
        // Later values never exceed the entry magnitude. A quotient by a
        // positive literal also keeps the entry sign until it reaches zero.
        const m=x.v.lo===null||x.v.hi===null?null:high(abs(x.v.lo),abs(x.v.hi));
        const quotient=step.shrink==='quotient';
        const lo=quotient?low(x.v.lo,0n):m===null?null:-m,hi=quotient?high(x.v.hi,0n):m;
        if(v.lo===null||(lo!==null&&lo>v.lo))v.lo=lo;
        if(v.hi===null||(hi!==null&&hi<v.hi))v.hi=hi;
       }else if(step.d>0n)v.lo=x.v.lo;
       else v.hi=x.v.hi;
       // A bound on one side of zero also proves the cell nonzero.
       if((v.lo!==null&&v.lo>0n)||(v.hi!==null&&v.hi<0n))v.nz=true;
      }
      inner.set(name,{...x,v});track(x.p,v);
     }
     const head=new Map(inner);
     if(k==='for'){
      fn.proofs.push('Line '+line+' · The loop visits '+(s.from?'each element of '+s.from+' once':s.count+' iterations')+'.');
      let iter;
      if(s.from){
       const xs=read(map,{name:s.from,line}).v;
       if(xs.cap===undefined)fail('TypeMismatch',line,'Loop over a collection or range.');
       iter=xs.t.startsWith('text')?Z(0n,255n):xs.cells?Z(...xs.cells):Z();
      }else iter=Z(s.start,s.start+BigInt(Math.max(0,s.count-1)));
      bind(inner,s,iter);
     }else if(k==='while'){
      condition(s,inner);refine(s.e,inner,true);
     }
     const stops=block(s.body,inner);
     if(k==='forever')done=true;
     else if(k==='while'){
      refine(s.e,head,false);
      for(const [name,x] of head)map.set(name,x);
     }else if(!stops)merge(map,[map,inner]);
    }else if(k==='assert'){
     condition(s,map);
     if(!s.counted&&!gridBound(s,map)&&!related().holds(s)&&!related().idle(s)){if(s.bounds)asks(/^(?:append|pop)\((\w+)/.exec(s.say||'')?.[1]);s.bounds?plain(unsafe({t:'bool'},s.code||'OutOfBounds',s),line):fail(s.callee?'Range':s.told?s.code:'Assertion',line,s.told?s.told:s.callee?'Cannot establish the input requirements of '+s.callee+'.':'No proof was found that this always holds.')}
     refine(e,map,true);
    }else if(k==='decreases'||k==='invariant')fail('Contract',line,'Write '+k+' first inside a loop'+(k==='decreases'?', or after the require and ensure lines of a function.':'.'));
    else if(k==='require'||k==='ensure')fail('Contract',line,'Start the function with require clauses, then ensure clauses.');
    else fail('Unsupported',line,'Unsupported statement.');
   }
   return done;
  }
  if(options.spans){fn.spans=new Map();fn.effort=options.effort;options.spans.set(fn.name,fn.spans)}
  try{if(!block(fn.body,env))fail('MissingReturn',fn.line,'A path can reach the end of the function.')}finally{if(options.spans){related();limits(fn)}}
  for(const g of fn.asked||[])if(!g.used&&!fn.probe)fail('TypeMismatch',g.line,'No error to propagate.');
  if(fn.sugar)fn.body=Sug.strip(fn.body,fn.hazards);
  for(const e of fn.bare||[]){const {a}=e;for(const k of Object.keys(e))delete e[k];Object.assign(e,a)}
  if(fn.probe){
   const r=related(),m=fn.probe.kept?r.measured():null;let never=r.never();
   if(fn.probe.kept&&!never&&!m){const s=Rel.analyze({...fn,probe:{...fn.probe,suppose:true}},whole,decl,defined);never=s.never();r.work+=s.work||0}
   Object.assign(fn.probe,{never,empty:r.empty,why:r.why,work:r.work,measure:m?.used,sound:(!fn.leans.size||r.calls())&&(!fn.probe.kept||!!m)});
  }
  if(written){
   // Lowering may have removed the calls. The written measure is about the source.
   const own={...self,service:true},g={...fn,service:true,mode:'open',body:written},to=name=>defs.get(name)||(name===fn.name?own:undefined);
   own.assertions=[...fn.assertions,...Rel.promises(g,written,decl,to,own).left];
   const r=Rel.analyze(g,written,decl,to).measured(fn.decreases);
   if(r?.ok)fn.measure=true;
   // Whether an operation can go wrong does not depend on a measure.
   else if(!options.risk)deny('Unbounded',fn.decreasesLine,r?.bad?'No proof was found that the call on line '+r.bad+' lowers '+(fn.decreases.length>1?'these measures in dictionary order':'this measure')+' and that '+(fn.decreases.length>1?'each has':'it has')+' a floor.':r?'No proof was found for this measure. Use sums, differences and products of parameters and lengths.':'This function never calls itself, so it needs no decreases.');
  }
  if(fn.closedForm){
   fn.body=fn.closedForm;
   delete fn.closedForm;
   fn.proofs.push('Optimization · Replace the sum from 1 to n with n × (n + 1) / 2 for positive n. Return the original base value for nonpositive n.');
  }
  if(fn.mode==='finite'&&!fn.proofs.some(t=>/^(Loop|Recursion)/.test(t)))
   fn.proofs.push('Termination · All loops are bounded and every called function has passed its checks.');
  if(fn.mode==='forever')fn.proofs.push('Halting · No path returns, so it never halts.');
  fn.failures=[...failures];
  if(hopeful&&!fn.failures.length)fail('TypeMismatch',hopeful,'No error to propagate.');
  // Its own calls were checked with fewer failures than it has. Check them again.
  if(fn.pact?.length)fn.pacts=related().pacts||[];
  if(fn.deep&&fn.failures.some(t=>!self.failures.includes(t))){now.failures.set(fn.id,[...new Set([...self.failures,...fn.failures])]);throw now}
  if(fn.fields){
   fn.outputs=fn.fields.map((f,i)=>returns.map(r=>r[i]).reduce(unite));
   fn.output={t:'record',errs:[]};
  }else fn.output=fn.type==='text'?decl(fn):returns.length?returns.reduce(unite):decl(fn);
  delete fn.output.upperOf;
  const sums=fn.assertions.filter(s=>s.sum);
  if(sums.length){
   const clause=sums[0],ps=fn.params.map(p=>p.name),t=clause.e;
   if(!tier(fn)||sums.length!==1||ps.includes(clause.index)||ps.includes('result')||clause.count!==ps[0]||
      !binary(t,'+')||!variable(t.a,ps[2])||!binary(t.b,'*')||!variable(t.b.a,ps[3])||
      !binary(t.b.b,'/')||!variable(t.b.b.a,clause.index)||!variable(t.b.b.b,ps[1]))
    fail('Specification',clause.line,'This loop and its declared per-unit sum do not agree under the supported pricing rule.');
   fn.priceSpec=true;
   fn.proofs.push('Output contract · Returned total equals the specified sum over every unit from zero to the declared count, excluding the upper endpoint.');
  }
  if(tier(fn)&&!fn.priceSpec)fn.proofs.push('Kept loop · Declare the per-unit sum with ensure to enable tier reduction.');
  if(!fn.probe?.cell.length)Post.prove({...fn,assertions:fn.assertions.filter(s=>!s.sum)},decl,math,VM,fail,s=>related().holds(s));
  fn.analysis=fn.type==='text'?{type:'text'}:fn.fields?{type:fn.record}:summary(fn.output);
  fn.layout=Array.from(locals,([p,v])=>({name:p.name,line:p.line,...summary(v)})).filter(x=>!x.name.startsWith('$'));
  // Recursion that no loop can replace still halts if some measure falls at every call.
  if(fn.mode==='open'&&['halt','mayhalt'].includes(fn.claim)&&!(options.prove===false&&fn.modifier==='mayhalt')&&!fn.loose&&!fn.leans.size){
   const m=fn.measure?{used:['the written measure']}:fn.rounds?null:related().measured();
   if(m){
    fn.mode='finite';fn.service=false;
    fn.proofs.push('Recursion · '+(!m.used.length?'No run gets as far as another call.':'Every call lowers '+(m.used.length>1?'('+m.used.join(', ')+') in dictionary order':m.used[0])+', and '+(m.used.length>1?'each has':'it has')+' a floor, so the calls run out.'));
   }
  }
  if(fn.mode==='open'&&wants(fn)&&!options.trust&&fn.leans.size){
   for(const name of fn.leans.keys())want(defs.get(name));
   if(fn.claim==='halt'){const [name,line]=[...fn.leans][0];try{unproved(defs.get(name),line)}catch(e){throw {...e,final:true}}}
  }
  if(fn.mode==='open')settle(fn,source,options,now);
  // How long is the list that this returns? The callers may use what can be proved.
  if(fn.gives&&!fn.gives.exact&&!fn.probe){
   if(!fn.promised)promise();
   fn.assertions=self.assertions;
  }
  defs.set(fn.name,fn);
 }
 // Functions that call each other were separated. Halting still needs a proof for both.
 for(const f of fns)if(f.mode==='finite'&&!f.probe)for(const {name,line} of f.partners||[]){
  // An analysis of f alone leaves g out. The proof for f covers the part of g that is in f.
  const g=defs.get(name);if(!g&&options.entry!==undefined||g.mode==='finite')continue;
  if(f.claim==='halt')try{unproved(g,line)}catch(e){throw {...e,final:true}}
  now.apart.add(f.id);now.modes.set(f.id,'open');throw now;
 }
 if(options.optimize!==false)for(const f of fns)optimizeTier(f);
 Cells.finish(fns,fns.stack,fail);
 return fns;
}
/* The function is safe, but the checker has no proof about halting. A claim
   now needs one from the halting machine (halt.js). Without a claim, none is
   needed: the program counts its steps, so it can be stopped. */
const verdicts=new Map(),kept=(map,key,make)=>{
 if(!map.has(key)){if(map.size>=64)map.delete(map.keys().next().value);map.set(key,make())}
 return map.get(key);
};
const deny=(code,line,message)=>{throw {diagnostic:true,ok:false,code,line,message,final:true}};
const machine=()=>typeof module!=='undefined'&&module.exports?require('./halt.js'):typeof Halting==='undefined'?null:Halting;
const asked=(source,entry,given)=>kept(verdicts,entry+'\n'+(given||'')+'\n'+signed(source),()=>machine().decide(source,{brief:true,entry,given}));
/* What is known about a helper without a halting proof: lists of conditions on
   its parameters. Each list settles the question for every input that meets it. */
function zones(source,f){
 if(f.claim==='nohalt'||!machine())return {halts:[],never:[]};
 const r=asked(source,f.name),lists=xs=>(xs||[]).filter(x=>x.cell?.every(c=>c.given&&!c.ghost&&!c.pass)).map(x=>x.cell.map(c=>c.given));
 return r.ok?{halts:lists(r.halts),never:lists(r.never)}:{halts:[],never:[]};
}
/* Which wrapping operations never leave their type? The function is analyzed as
   written, with every wrapping in place, so what is proved about it is true. A
   wrapping that never does anything is then left out, which changes no run, and
   the rest of the compiler sees ordinary arithmetic. That can prove more, so
   ask again until nothing changes. */
const dried=new Map(),none=new Set();
function tamed(source){
 if(!/\b(?:rust|wrap|clamp|Wrap|Clamp|policy)\b/.test(source))return none;
 if(dried.has(source))return dried.get(source);
 const dry=kept(dried,source,()=>new Set()),wet=new Set(),names=[];
 try{const fns=parse(source);if(fns.sized?.size)names.push(...fns.map(f=>f.name))}catch(e){if(!e?.diagnostic)throw e}
 for(const entry of names)for(let rounds=0;rounds<8;rounds++){
  let f;try{f=compile(source,{optimize:false,entry,risk:true,machine:false,dry}).at(-1)}catch(e){if(!e?.diagnostic)throw e;break}
  // Without its wrapping, the same must still be provable. If not, the wrapping stays.
  let changed=false;
  for(const [id,yes] of f.calm){
   if(yes&&!dry.has(id)&&!wet.has(id)){dry.add(id);changed=true}
   else if(!yes&&dry.has(id)){dry.delete(id);wet.add(id);changed=true}
  }
  if(!changed)break;
 }
 return dry;
}
const signed=source=>[...tamed(source)].join()+'\n'+source;   // an answer holds for one form of the program
/* The same for divisions and indexes. ask() is the whole answer about one function. */
const any=(x,f)=>Array.isArray(x)?x.some(y=>any(y,f)):!!x&&typeof x==='object'&&(!!f(x)||Object.values(x).some(y=>typeof y==='object'&&any(y,f)));
const selfish=(x,name)=>Array.isArray(x)?x.some(y=>selfish(y,name)):!!x&&typeof x==='object'&&(x.k==='call'&&x.name===name||Object.values(x).some(y=>typeof y==='object'&&selfish(y,name)));
const Safe=()=>typeof module!=='undefined'&&module.exports?require('./safety.js'):typeof Safety==='undefined'?null:Safety;
const faults=new Map(),opened=new Map();
const ask=(source,entry,options)=>options.machine===false||options.probe?.fault&&options.entry===entry||!Safe()?null:
 kept(faults,entry+'\n'+signed(source),()=>Safe().decide(source,{brief:true,entry}));
// How the rules read a function by itself: does every run of it end?
const opening=(source,fn)=>kept(opened,fn.name+'\n'+signed(source),()=>({mode:compile(source,{optimize:false,entry:fn.name,risk:true}).at(-1).mode}));
// For an analysis, the length of an array whose size never changes is a number.
function sized(params,body){
 const sizes=new Map(),each=(x,f)=>{if(Array.isArray(x))x.forEach(y=>each(y,f));else if(x&&typeof x==='object'){f(x);for(const y of Object.values(x))if(y&&typeof y==='object')each(y,f)}};
 const note=(name,n)=>sizes.set(name,sizes.has(name)&&sizes.get(name)!==n?null:n);
 for(const p of params)note(p.name,p.exact||null);
 each(body,s=>{if(['array','var','let','for'].includes(s.k)&&s.name)note(s.name,s.k==='array'&&s.exact||null)});
 each(body,e=>{if(e.k==='call'&&e.name==='len'&&e.args?.length===1&&e.args[0].k==='name'&&sizes.get(e.args[0].name)){const v=BigInt(sizes.get(e.args[0].name));delete e.name;delete e.args;Object.assign(e,{k:'num',v})}});
 return body;
}
function settle(fn,source,options,now){
 const {claim,line}=fn;
 const wanted=claim==='mayhalt'&&now.wanted.has(fn.id)&&!fn.leans.size&&!now.apart.has(fn.id);
 if(claim==='mayhalt'&&!wanted){fn.proofs.push('Halting · No claim and no proof. The program counts its steps.');return}
 if(options.trust)return;   // the halting machine asks only whether the program is safe
 const Machine=machine();
 // A true promise needs only the inputs it is about.
 if(claim==='somehalt'&&Machine&&options.machine!==false){
  const r=asked(source,fn.name,'when');
  if(!r.none&&r.verdict==='halts'&&r.exact){
   if(asked(source,fn.name,'otherwise').none)deny('Unbounded',line,'Every input meets this condition. Use halt def.');
   fn.proofs.push('Halting · Every admitted input that meets the condition returns. Nothing is said about the others.');return;
  }
 }
 const r=!Machine||options.machine===false?null:asked(source,fn.name),known=r?.ok?r.verdict:'unknown';
 const one=(xs,verb)=>{const x=xs?.find(x=>!x.bare);return x&&(x.when==='always'?(verb==='never halts'?'No input makes it halt.':'It '+verb+' for every input.'):x.when?'It '+verb+' when '+x.when+'.':'')};
 const halts=one(r?.halts,'halts'),never=one(r?.never,'never halts'),mixed=one(r?.mixed,'halts or not, depending on what it reads,'),said=[halts,never,mixed].filter(Boolean).join(' ');
 if(claim==='halt'||wanted){
  if(known==='halts'&&r.exact){fn.mode='finite';fn.service=false;fn.proofs.push('Halting · The halting machine proved that every admitted input returns.');return}
  if(wanted){fn.proofs.push('Halting · No claim and no proof. The program counts its steps.');return}
  const why=now.why.get(fn.id);
  deny('Unbounded',why?.line??line,(why?.message??'No halting proof was found.')+(never||mixed?' '+said:' If you know what falls each time, name it with decreases.')+' Use mayhalt def to make no claim.');
 }
 if(claim==='nohalt'){
  if(known==='never'&&r.exact){fn.mode='forever';fn.proofs.push('Halting · The halting machine proved that no admitted input returns.');return}
  deny('NotForever',now.why.get(fn.id)?.line??line,halts||mixed?'This function can halt. '+said:'No proof was found that it never halts. Use mayhalt def to make no claim.');
 }
 // Under the condition, or outside it: is every such input proved to halt, or never to halt?
 const under=given=>!Machine||options.machine===false?{verdict:'unknown'}:asked(source,fn.name,given);
 const every=(r,verdict)=>r.verdict===verdict&&r.exact;
 if(claim==='somehalt'){
  const r=under('when');
  if(r.none)deny('Unbounded',line,'No input meets this condition, so it promises nothing.');
  const bad=one(r.never,'never halts'),reads=one(r.mixed,'halts or not, depending on what it reads,');
  deny('Unbounded',line,(bad?'This promise is false. Among these inputs, '+(r.never.find(x=>!x.bare).when==='always'?'none halts.':bad[0].toLowerCase()+bad.slice(1)):reads?'This promise is false. '+reads:'No proof was found that every one of these inputs halts.')+(halts?' '+halts:'')+' Use mayhalt def to make no claim.');
 }
 if(known==='depends'&&r.exact&&(mixed||halts&&never)){
  if(fn.when){
   const a=under('when'),fits=!a.none&&every(a,'halts'),b=fits?under('otherwise'):{};
   if(!fits||b.none||!every(b,'never')){
    const wrong=one(a.never,'never halts'),missed=one(b.halts,'halts');
    deny('NotDependent',line,'The condition of a splithalt function must hold for exactly the inputs that halt. '+(mixed?'What it reads matters too, so leave the condition out. '+mixed:wrong&&!wrong.includes('every input')?'Among the inputs that meet it, '+wrong[0].toLowerCase()+wrong.slice(1):missed&&!missed.includes('every input')?'Among the others, '+missed[0].toLowerCase()+missed.slice(1):said));
   }
  }
  fn.proofs.push('Halting · Every input is decided. '+said);return;
 }
 if(known==='depends')deny('NotDependent',line,'A splithalt function needs an answer for every input. '+said+' Not decided: '+r.unknown.join('; ')+'. To promise only the inputs that halt, use somehalt def with a condition after when.');
 deny('NotDependent',line,known==='halts'?fn.leans.size?'This function always halts, but '+[...fn.leans.keys()].join(' and ')+' may not. A halt function needs a proof for every function it calls, so use mayhalt def.':'This function always halts. Use halt def.':known==='never'?'This function never halts. Use nohalt def.':
  'A splithalt function needs inputs that halt and inputs that never do, all proved. '+(said||'Neither was found.')+(halts?' To promise only those, use somehalt def with a condition after when.':' Use mayhalt def to make no claim.'));
}
/* Try the strictest reading of each function first. When one fails, read that
   function as one that may run forever and start again.
   options.prove false: a written mayhalt def is not tried for a proof.
   options.machine false: accept only what this checker proves by itself. */
const plans=new Map();
const Clever=()=>typeof module!=='undefined'&&module.exports?require('./smart.js'):typeof Smart==='undefined'?null:Smart;
/* The program with a range in the place of every smart int. */
function ranged(source){
 source=claimed(source).source;
 if(typeof source!=='string'||!source.includes('smart')||!Clever()?.asks(source))return source;
 const r=Clever().find(source,{deep:true});if(r.error)throw r.error;
 return r.source;
}
// The claims about time and space, and the program without them. See cost.js.
const Price=()=>typeof module!=='undefined'&&module.exports?require('./cost.js'):typeof Cost==='undefined'?null:Cost;
const claimed=source=>Price()?.split(source)||{source,claims:[]};
// A single request can try more than one native emitter. Keep a serialized
// copy of its last default, successfully checked program while planning.
// Each emitter receives an independent graph (including Map and Set keys).
// No worker or disk cache survives the request. Extension and diagnostic
// paths always run normally, without reusing a relaxed admission result.
let emitSnapshot=null;
function withEmitterGraphs(plan){
 if(typeof module==='undefined'||!module.exports||plugins.length||stages||emitSnapshot)return plan();
 const saved=last;
 last=null;emitSnapshot={};
 try{return plan()}
 finally{last=saved;emitSnapshot=null}
}
function compile(source,options={}){
 // A default compilation has discharged every check, including claims and
 // plugin contracts. Internal queries with relaxed checks are never reusable
 // as an admission decision. Emitters receive their own mutable graph.
 if(stages&&typeof source==='string'&&!Object.keys(options).length)
  return stages.memo('safety',source,()=>compileProgram(source,options));
 if(emitSnapshot&&typeof source==='string'&&!Reflect.ownKeys(options).length&&Object.getPrototypeOf(options)===Object.prototype){
  const v8=require('node:v8');
  if(emitSnapshot.source===source){
   try{return v8.deserialize(emitSnapshot.bytes)}
   catch{emitSnapshot={}} // A failed clone is a miss, never a diagnostic.
  }
  const fns=compileProgram(source,options);
  try{
   if(require('./stagecache.js').plain(fns)){
    const bytes=v8.serialize(fns);
    if(bytes.length<=2*1024*1024)emitSnapshot={source,bytes};
   }
  }catch{} // Some graphs have nonportable state. Recompile those as usual.
  return fns;
 }
 return compileProgram(source,options);
}
function compileProgram(source,options){
 const {source:plain,claims:costs}=claimed(source),fns=translate(ranged(plain),options);
 const optimize=!costs.length&&options.optimize!==false&&options.identities!==false&&!options.probe&&!options.risk&&!options.trust&&options.entry===undefined&&typeof module!=='undefined'&&module.exports;
 const folded=optimize?require('./rangefold.js').optimize(fns):null;
 for(const f of fns)if(f.pendingRange){
  if(!folded?.has(f))fail('Budget',f.pendingRange,'Too many iterations.');
  delete f.pendingRange;
 }
 // Questions about a part of the program leave the claims alone.
 if(costs.length&&!options.probe&&!options.risk&&!options.trust&&options.entry===undefined&&options.optimize!==false)Price().verify(fns,costs,decl);
 // Keep source analyses, service step counts and priced programs unchanged.
 // Identity rewriting belongs to the VM/code generator. Native
 // admission still performs range-budget checks and cost obligations.
 if(optimize && !(options.nativeAdmission && !plugins.length)){
  const identities=require('./identities.js');
  for(const f of fns)identities.optimize(f);
 }
 for(const plugin of plugins)plugin.optimized?.(fns,fail);
 return fns;
}
/* Checking a program and writing its machine code begin with the same step. look gives the
   result to read, and keeps it for the next one. take gives it away, to be changed. */
let last=null,stages=null;
function withStageCache(settings,build){
 const cache=require('./stagecache.js')(settings);
 last=null;stages=cache;
 try{
  const result=build();
  if(cache)result.cacheStats=cache.stats;
  return result;
 }finally{last=null;stages=null}
}
const look=source=>{if(last?.source!==source){last=null;last={source,fns:compile(source)}}return last.fns};
const take=source=>{const fns=look(source);last=null;return fns};
function translate(source,options){
 try{return attempt(source,options)}
 catch(e){
  // Leaving out a wrapping must never cost a program. With all of them it means the same.
  const dry=!options.dry&&e?.diagnostic&&dried.get(source);if(!dry?.size)throw e;
  dried.set(source,new Set());
  try{return attempt(source,options)}catch(x){dried.set(source,dry);throw x?.diagnostic?e:x}
 }
}
function attempt(source,options){
 const plan=kept(plans,[options.prove,options.machine,options.effort,!!options.probe,!!options.risk,JSON.stringify(options.probe?.fault),!!options.trust,options.entry,options.dry?[...options.dry].join():'',options.promised?JSON.stringify([...options.promised],(k,v)=>typeof v==='bigint'?String(v):v):'',signed(source)].join('\n'),()=>({modes:new Map(),failures:new Map(),why:new Map(),wanted:new Set(),apart:new Set(),strict:new Set(),pact:new Map(),fell:new Map(),firm:new Set()}));
 for(let rounds=0;;rounds++){
  // Each round settles something new about one of at most 16 functions.
  if(rounds>400)fail('Budget',1,'The checker could not settle how these functions depend on each other.');
  const now={...plan,at:-1,fns:null};
  try{return build(source,options,now)}
  catch(e){
   if(e===now)continue;
   const f=now.fns?.[now.at];
   // How far the analyses had to go helps the next question about this text, refused or not.
   if(e?.diagnostic&&now.fns)for(const x of [e,...plan.why.values()])Object.defineProperty(x,'took',{value:new Map([...promised(now.fns)].filter(([k])=>k.endsWith(' took'))),configurable:true,enumerable:false});
   if(e?.final)delete e.final,fail(e.code,e.line,e.message);
   if(!e?.diagnostic||!f||options.probe&&f===now.fns.at(-1))throw e;
   const first=plan.why.get(f.id);
   if(f.mode==='open'){
    // Which refusal helps? Without a claim, halting was never the problem. Neither was it if a list may be full.
    if(!first||first.code==='Unbounded'&&['Capacity','Empty'].includes(e.code)||(f.claim==='mayhalt'||!f.modifier)&&first.code==='Unbounded'||f.claim==='nohalt'&&first.code==='NotForever')throw e;
    throw first;
   }
   // A default def can still expose a more specific bounds or capacity
   // diagnostic on the open pass. settle still requires a termination proof.
   const internal=options.optimize===false||options.entry!==undefined||options.risk||options.trust;
   if(f.claim==='halt'&&(options.machine===false&&(f.modifier||internal)||e.code!=='Unbounded'))throw e;
   plan.modes.set(f.id,'open');plan.why.set(f.id,e);
  }
 }
}
function check(source,opts={}){return guard(()=>{
 const program=Object.keys(opts).length?compile(source,opts):look(source),f=program.at(-1);
 const proofs=program.flatMap(fn=>fn.proofs.map(p=>program.length===1?p:(fn.sourceName||fn.name)+' · '+p));
 return {ok:true,name:f.name,mode:f.mode==='finite'?'halt':f.mode==='forever'?'nohalt':['somehalt','splithalt'].includes(f.claim)?f.claim:'mayhalt',claimed:f.modifier,unit:!!f.unit,frames:f.frames,storage:f.resources,vectors:f.vectors,fallible:f.maybe,type:f.type,returns:f.analysis,locals:f.layout,errors:f.failures,proofs,...(f.effectContract?{effects:f.effectContract}:{})};
})}
function run(source,args=[],opts={}){return guard(()=>{
 const fns=compile(source,opts);
 const r=VM.execute(fns,args,opts);
 if(r.ok&&fns.at(-1).unit&&opts.hideUnit)return {ok:true};
 return r;
})}
// Stricter deployment gate. No source I/O or fallible signatures anywhere,
// even in an unused helper. External input validation remains mandatory.
function certify(source,{scalar=false}={}){
 return guard(()=>{
  const fns=compile(source,{machine:false});
  const witnesses=[];
  function pure(body){
   for(const s of body){
    if(s.k==='print')fail('Effects',s.line,'The strict computational core cannot perform I/O.');
    if(scalar&&s.arms?.some(arm=>arm.tag==='_'))
     fail('Wildcard',s.line,'Name each handled error in a strict scalar program.');
    if(s.yes){pure(s.yes);pure(s.no)}
    if(s.body)pure(s.body);
    if(s.arms)for(const arm of s.arms)pure(arm.body);
   }
  }
  for(const f of fns){
   if(f.externalIO||f.mode!=='finite'||f.unit||f.maybe||f.failures.length)
    fail('Effects',f.line,'The strict core requires functions that are proved to halt and return plain integers.');
   // An output buffer belongs to the implementation of a value return.
   // A write through an ordinary parameter is observable by its caller.
   if(f.params.some(p=>p.changed&&!p.out))
    fail('Effects',f.line,'A pure computation cannot change a caller-owned array.');
   pure(f.body);
   if(scalar){
    if(f.fields||f.gives||f.result||f.type!=='int'||f.resources||f.num||f.wraps)
     fail('WitnessUnsupported',f.line,'Strict scalar certification needs ordinary integer functions.');
    if(f.customPolicy||any(f.body,x=>x.wraps||x.within||x.num?.how==='wrap'||x.num?.how==='clamp'))
     fail('ArithmeticPolicy',f.line,'Use exact arithmetic or prove that each bounded value fits.');
    witnesses.push({function:f.name,inputs:require('./witness')(f,fail)});
   }
  }
  const entry=fns.at(-1);
  return {ok:true,name:entry.name,profile:scalar?'strict scalar':'pure halting',functions:fns.length,
   ...(scalar?{witnesses}:{}),requirements:entry.params.map(p=>({
   name:p.name,type:p.writtenType||p.declaration||p.type,minimum:(p.floor??p.domain?.[0])?.toString(),
   maximum:(p.ceiling??p.domain?.[1])?.toString(),nonzero:p.nonzero||undefined
  })),relations:entry.requires.map(s=>'line '+s.line),outputContracts:entry.assertions.length,proofs:fns.flatMap(f=>f.proofs.map(p=>f.name+' · '+p)),
  scope:'Compiler checks on admitted inputs. The host supplies sufficient time, memory and correct external data.'};
 });
}
// Project a fresh source-shaped IR only after ordinary admission. In
// particular, the large-range budget still requires successful elimination.
// Never release an unoptimized over-budget program to an execution target.
function proofTerm(source){
 const optimized=compile(source,{machine:false});
 const {source:plain,claims}=claimed(source);
 if(claims.length)fail('ProofUnsupported',1,'The core theorem does not cover resource contracts.');
 const program=translate(ranged(plain),{machine:false,optimize:false});
 const {project}=require('./soundness.js');
 const original=project(program,fail),after=project(optimized,fail);
 if(original.models.length!==after.models.length)
  fail('ProofUnsupported',1,'The optimizer changed the function set.');
 for(const [i,m] of original.models.entries()){
  const {body:before,...left}=m,{body:out,...right}=after.models[i];
  if(JSON.stringify(left)!==JSON.stringify(right))
   fail('ProofUnsupported',1,'The optimizer changed the input or result contract.');
  m.optimized=out;
 }
 return {...original,optimizedNodes:after.nodes};
}
// What was proved about the results of these functions, for compiling the same functions with narrower ranges.
const promised=fns=>new Map(fns.flatMap(f=>[...f.promised?[[f.name,f.promised]]:[],...f.took?[[f.name+' took',f.took]]:[]]));
// Inspection only. Parsed nodes have not passed admission or termination
// checks. The ordinary build and execution APIs always call compile().
const inspect=Object.freeze({tokens:lines,parsed:source=>parse(source)});
return {inspect,createTypes,again:Again.counts,tier,decl,compile,withStageCache,withEmitterGraphs,proofTerm,promised,look,take,ranged,claimed,check,certify,run,readArgs:VM.readArgs,given:Sug.given,plainly:Sug.plainly};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Raptor;
