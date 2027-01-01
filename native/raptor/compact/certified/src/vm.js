/* Reference VM for the checked exact-int AST, shared by the CLI and browser.
   Integer data never passes through Number, even when arriving as JSON. */
const ExactVM=(()=>{
'use strict';
const IO=typeof module!=='undefined'&&module.exports?require('./boundary.js'):Boundary;
const FP=typeof module!=='undefined'&&module.exports?require('./finite.js'):Finite;
const RC=typeof module!=='undefined'&&module.exports?require('./perceus.js'):null;
const decimal=/^[+-]?[0-9]+$/;

// JSON.parse would round a bare integer before the VM could examine it.
// Lex integers ourselves and let JSON.parse handle escapes in strings only.
function readArgs(source){
 if(typeof source!=='string')throw new TypeError('Expected a JSON argument array.');
 let pos=0;
 const number=/-?(?:0|[1-9][0-9]*)/y,string=/"(?:[^"\\]|\\.)*"/y;
 function error(){throw new SyntaxError('Expected a JSON array of integers, strings or arrays at column '+(pos+1)+'.')}
 function skip(){while(pos<source.length&&' \n\r\t'.includes(source[pos]))pos++}
 function take(ch){skip();if(source[pos]!==ch)return false;pos++;return true}
 function array(){
  if(!take('['))error();
  const out=[];
  if(take(']'))return out;
  do{
   skip();
   if(source[pos]==='[')out.push(array());
   else{
    const pattern=source[pos]==='"'?string:number;
    pattern.lastIndex=pos;
    const match=pattern.exec(source);
    if(!match)error();
    pos=pattern.lastIndex;
    out.push(pattern===string?JSON.parse(match[0]):BigInt(match[0]));
   }
  }while(take(','));
  if(!take(']'))error();
  return out;
 }
 const args=array();
 skip();
 if(pos!==source.length)error();
 return args;
}
const reasons={
 Overflow:'The number is too large for its type.', Underflow:'The number is too small for its type.', DivideByZero:'The divisor is zero.', OutOfBounds:'The index is outside this input.',
 Invalid:'This input is invalid.', Empty:'The input is empty.', NotFound:'No matching value was found.',
 Capacity:'The declared capacity was exceeded.', NumberFormat:'Expected an optional sign followed by ASCII decimal digits.',
 FuelExhausted:'The program reached its step limit.'
};
const ok=value=>({ok:true,value});
const bad=(code,line,message)=>({ok:false,code,line,message:message||reasons[code]||code});
// Only host failures and violated contracts bypass source-level handlers.
class Stop {constructor(result){this.result=result}}
function stop(...args){throw new Stop(bad(...args))}
function integer(x,line){
 if(typeof x==='bigint')return x;
 if(typeof x==='string'&&!decimal.test(x))stop('NumberFormat',line);
 if(Number.isSafeInteger(x)||typeof x==='string')return BigInt(x);
 stop('Invalid',line,'Expected an exact integer. Pass large JS inputs as bigint or decimal strings.');
}
function qualifier(p,x,line){
 if((p.floor!==undefined&&x<p.floor)||(p.ceiling!==undefined&&x>p.ceiling))
  stop('Invalid',line,'Input violates the requirement for '+p.name+'.');
 if(p.nonzero&&x===0n)stop('Invalid',line,'Expected '+p.name+' to be nonzero.');
 if(p.domain&&(x<p.domain[0]||x>p.domain[1]))
  stop('Invalid',line,'Expected '+p.name+' in '+p.domain.join('..')+'.');
 return x;
}
function input(p,v,line){
 const slice=/^(text|int)\[(=?)([0-9]+)\]$/.exec(p.type);
 const text=p.type==='text'||slice?.[1]==='text';
 if(!slice&&!text)return qualifier(p,integer(v,line),line);
 const cap=slice?Number(slice[3]):Infinity;
 if(text&&typeof v==='string'){
  if(v.length>cap)stop(p.exact||slice?.[2]?'Invalid':'Capacity',line);
  v=new TextEncoder().encode(v);
 }else if(!Array.isArray(v))stop('TypeMismatch',line,'Expected an array for '+p.name+'.');
 if((p.exact||slice?.[2])&&v.length!==cap)stop('Invalid',line,'Expected exactly '+cap+' elements in '+p.name+'.');
 if(v.length>cap)stop('Capacity',line,'At most '+cap+' elements fit in '+p.name+'.');
 if(!text)return Array.from(v,value=>{
  const x=integer(value,line);
  if(p.cells&&(x<p.cells.domain[0]||x>p.cells.domain[1]))stop('Invalid',line,'Expected each element of '+p.name+' in '+p.cells.domain.join('..')+'.');
  return x;
 });
 if(v instanceof Uint8Array)return v;
 return Uint8Array.from(v,value=>{
  const x=integer(value,line);
  if(x<0n||x>255n)stop('Invalid',line,'Expected a UTF-8 byte.');
  return Number(x);
 });
}
function parseIntBytes(xs,line){
 // Decode bytes literally, including any leading BOM. Only ASCII digits
 // and one optional leading sign are legal. Chunking bounds call arity.
 let text='';
 for(let i=0;i<xs.length;i+=8192)text+=String.fromCharCode(...xs.subarray(i,i+8192));
 return decimal.test(text)?ok(BigInt(text)):bad('NumberFormat',line);
}
function calc(a,b,op,line){
 switch(op){
  case '+':return ok(a+b);
  case '-':return ok(a-b);
  case '*':return ok(a*b);
  case '/':return b===0n?bad('DivideByZero',line):ok(a/b);
  case '%':return b===0n?bad('DivideByZero',line):ok(a%b);
  case 'min':return ok(a<b?a:b);
  case 'max':return ok(a>b?a:b);
  case '==':return ok(BigInt(a===b));
  case '!=':return ok(BigInt(a!==b));
  case '<':return ok(BigInt(a<b));
  case '<=':return ok(BigInt(a<=b));
  case '>':return ok(BigInt(a>b));
  case '>=':return ok(BigInt(a>=b));
  default:stop('Internal',line,'Unknown operator '+op+'.');
 }
}
// The names of a block: its own and those of the blocks around it. Listed, the outer ones come first.
class Scope{
 constructor(up){this.up=up;this.own=null}
 get(name){for(let s=this;s;s=s.up)if(s.own){const c=s.own.get(name);if(c!==undefined)return c}return undefined}
 set(name,cell){(this.own??=new Map()).set(name,cell);return this}
 [Symbol.iterator](){const all=[],m=new Map();for(let s=this;s;s=s.up)if(s.own)all.push(s.own);for(const own of all.reverse())for(const [k,c] of own)m.set(k,c);return m[Symbol.iterator]()}
}
// Is there the room that a function asks of its callers? Its callers prove that. Whoever runs it alone does not.
const passes_={'<':(x,c)=>x<c,'<=':(x,c)=>x<=c,'>':(x,c)=>x>c,'>=':(x,c)=>x>=c,'==':(x,c)=>x===c,'!=':(x,c)=>x!==c};
// No list has 2^4096 places, so a larger power says no more.
const power_=(k,n)=>k**(n>4096n?4096n:n>0n?n:0n),digits_=(k,n)=>{let d=0n;for(;n>0n;n/=k)d++;return d};
const roomy=({how,from,cap,kind:k},xs)=>(how==='from'?xs[from]:xs[from][0])*(k.over||1n)+(k.grow?k.times*power_(k.grow,xs[k.by])+k.plus:k.parts?k.times*digits_(k.parts,xs[k.by])+k.plus:k.less!==undefined?xs[k.by]-xs[k.less]+k.plus:k.times!==undefined?k.times*xs[k.by]+k.plus:k.at!==undefined?BigInt([...xs[k.at]].filter(x=>passes_[k.op](x,k.c)).length):k.of!==undefined?BigInt(xs[k.of].length)-xs[k.by]:k.by!==undefined?xs[k.by]:k.n)<=cap*(k.over||1n)&&(k.here===undefined||passes_[k.op](xs[k.at][Number(xs[k.here])],k.c));
function execute(fns,args,opts={}){
 let line=0;
 try{
  const main=fns[fns.length-1],defs=new Map(fns.map(fn=>[fn.name,fn]));
  line=main.line;
  if(!Array.isArray(args)||args.length!==main.params.length)
   stop('Arity',line,'Supply exactly '+main.params.length+' arguments as an array'+(main.params.some(p=>p.name.includes('.'))?': '+main.params.map(p=>p.name).join(', '):'')+'.');
  /* opts.meter counts the steps and the words of memory of a run, as cost.js defines them:
     one step for each operation on numbers that fit a word, and more for longer ones. */
  const M=opts.meter;let W=64;
  const bound=M&&opts.arithmeticLimit?1n<<opts.arithmeticLimit:null;
  // Observers of individual operations see the original checked program.
  const optimizeRC=RC && opts.perceus!==false && !M && !opts.trip && !opts.saw &&
    !opts.visit && !opts.handled && !opts.put && !opts.statement;
  const stats=opts.rcStats;
  if(stats)Object.assign(stats,{allocations:0,duplicates:0,moves:0,drops:0,detaches:0,inPlace:0,frees:0,copiedElements:0});
  function drop(cell){
   if(!cell.rc)return;
   if(stats)stats.drops++;
   if(--cell.rc.refs===0&&stats)stats.frees++;
   cell.rc=null;cell.value=null;
  }
  function writable(cell){
   if(!cell.rc)return;
   if(cell.rc.refs===1){if(stats)stats.inPlace++;return}
   const copy=cell.value.slice();
   cell.rc.refs--;cell.rc={refs:1};cell.value=copy;
   if(stats){stats.detaches++;stats.allocations++;stats.copiedElements+=copy.length}
  }
  const long=v=>v>=-(1n<<62n)&&v<1n<<62n?1:Math.ceil((v<0n?-v:v).toString(2).length/W);
  // A list is made with nothing in it: room says how many elements it can hold.
  const space=xs=>xs.room??xs.length;
  const room=v=>typeof v==='bigint'?long(v):Array.isArray(v)?v.reduce((s,x)=>s+(typeof x==='bigint'?long(x):1),space(v)-v.length):1;
  if(M){
   Object.assign(M,{steps:0,words:0,peak:0});
   for(const a of args)for(const v of Array.isArray(a)?[a.length,...a]:typeof a==='string'?[a.length]:[a])W=Math.max(W,4*BigInt(v<0?-BigInt(v):v).toString(2).length);
  }
  const claimed=n=>{M.words+=n;if(M.words>M.peak)M.peak=M.words};
  const scope=env=>{const m=new Scope(env);if(M)m.mine=[];return m};
  const leave=env=>{if(M)for(const c of env.mine)M.words-=c.words};
  // The first n elements of an array. Whoever changes them changes the array.
  const part=(xs,n)=>{const p=new Proxy(xs,{get:(xs,k)=>k==='length'?n:k==='room'?undefined:xs[k]});if(owners.has(xs))owners.set(p,owners.get(xs));return p};
  const owners=new WeakMap();   // whose memory an array is part of, also while another function changes it
  const store=(env,cell)=>{if(M){cell.words=Array.isArray(cell.value)?room(cell.value):long(cell.value);env.mine.push(cell);M.steps+=cell.decl?.blank?1:cell.words+(Array.isArray(cell.value)?1:0);claimed(cell.words)}return cell};
  const effort=(a,b,op,out)=>{
   if(op==='*'||op==='/'||op==='%')return long(a)*long(b);
   return Math.max(long(a),long(b),'+-'.includes(op)&&out.ok?long(out.value):1);
  };
  // Functions without a halting proof count their steps. A limit is optional.
  let fuel=opts.fuel??Infinity;
  if(main.service&&fuel!==Infinity&&(!Number.isSafeInteger(fuel)||fuel<0))stop('Policy',line,'The step limit is a whole number and at least 0.');
  function transition(at){
   if(fuel--===0)stop('FuelExhausted',at);
  }
  function readByte(at){
   let b;
   try{b=opts.readByte?.()}
   catch{return bad('ReadError',at,'The input stream failed.')}
   if(!Number.isInteger(b)||b< -1||b>255)return bad('ReadError',at,'Expected a byte or end of input.');
   return b===-1?bad('EndOfFileError',at,'The stream has ended.'):ok(BigInt(b));
  }
  // Only the safety machine meets a value that does not fit. For it, note each check.
  const misses={over:(x,c)=>x>c.limit,under:(x,c)=>x<c.limit,zero:x=>x===0n},named={over:'Overflow',under:'Underflow',zero:'Nonzero',need:'Requirement'};
  /* Calls inside an expression. The first ones use the stack of the host. Deeper ones
     are kept on the heap, one generator for each call, so the stack never fills. */
  let nested=0,alive=0;
  function call(fn,inputs){
   if(!fn.deep)return frame(fn).run(inputs);
   if(nested<200){nested++;try{return frame(fn).run(inputs)}finally{nested--}}
   const stack=[frame(fn).slow(inputs)];let reply;alive++;
   try{
    while(stack.length){
     const step=stack.at(-1).next(reply);
     if(step.done){stack.pop();alive--;reply=step.value}
     else{if(++alive>(opts.depth??1000000))stop('HostLimit',line,'More than a million calls are open at once. A native build has more room.');stack.push(frame(fn).slow(step.value));reply=undefined}
    }
   }finally{alive-=stack.length}
   return reply;
  }
  const inner=new WeakMap(),within=(x,name)=>{   // is there a call to the function itself in x?
   if(!x||typeof x!=='object')return false;
   let v=inner.get(x);if(v===undefined)inner.set(x,v=x.k==='call'&&x.name===name||(Array.isArray(x)?x:Object.values(x)).some(y=>typeof y==='object'&&within(y,name)));
   return v;
  };
  // One set of helpers for each function, made once. Each call has its own cells and its own early.
  const frames=new Map(),frame=fn=>{let f=frames.get(fn);if(!f)frames.set(fn,f=framed(fn));return f};
  function framed(fn){
   const program=optimizeRC?RC.lower(fn):fn.body;
   function executeBody(env){
    if(program===fn.body)return block(program,env);
    env.roots=[];
    try{return block(program,env)}
    finally{for(const cell of env.roots)drop(cell)}
   }
   // Nested blocks share outer cells but own their declared locals.
   let early=null;
   /* Only the safety machine runs programs with an operation that is not proved safe.
      Such an operation ends the run, also inside a match, and the result says where. */
   const halt=r=>r.stuck?early=r:r;
   const stuck=(r,e)=>r.ok?(opts.visit&&e.site!==undefined&&opts.visit(e,fn),r):(opts.handled&&e.handled!==undefined&&opts.handled(e,fn),halt({...r,site:e.site,stuck:!!e.check}));
   const miss=(list,x,at)=>{
    for(const c of list||[]){
     if(c.check&&misses[c.k](x,c))return halt({...bad(named[c.k],at),site:c.n,stuck:true});
     if(opts.visit)opts.visit({site:c.n},fn);
    }
   };
   // The types and requirements of the function that e calls.
   const admit=(e,xs)=>{
    for(let i=0;i<xs.length;i++){const m=miss(e.fits?.[i],xs[i],e.line);if(m)return m}
    if(!e.need)return;
    if(e.need.check){
     const env=new Map(e.need.params.map((p,i)=>[p,{value:xs[i]}]));
     for(const d of e.need.demands)if(!expr(d,env).value)return halt({...bad('Requirement',e.line),site:e.need.n,stuck:true});
    }
    if(opts.visit)opts.visit({site:e.need.n},fn);
   };
   const enter=(e,xs,helper)=>{
    const m=admit(e,xs);if(m)return m;
    if(helper===fn&&opts.trip&&opts.trip({k:'call',line},new Map(),fn))stop('FuelExhausted',line);
    if(helper===fn&&fn.service)transition(line);
   };
   function expr(e,env){
    if(e.within&&opts.handled){   // the safety machine wants to know when a number wraps
     const {within,...x}=e,r=expr(x,env);
     if(r.ok&&(r.value<within.lo||r.value>within.hi))opts.handled({handled:within.n},fn);
     return r;
    }
    line=e.line;
    switch(e.k){
     case 'known':return ok(e.value);
     case 'num':return ok(integer(e.v,line));
     case 'name':return ok(env.get(e.name).value);
     case 'part':return ok(part(env.get(e.name).value,Number(env.get(e.top).value)));
     case 'index':{
      if(M)M.steps++;
      const i=expr(e.index,env);
      if(!i.ok)return i;
      const xs=env.get(e.name).value;
      const there=i.value>=0n&&i.value<(e.top?env.get(e.top).value:BigInt(space(xs)));
      if(there&&xs[i.value]==null)throw Error('Internal: line '+e.line+' reads a place of '+e.name+' that nothing was written to.');
      return stuck(there?ok(BigInt(xs[i.value])):bad('OutOfBounds',e.line),e);
     }
     case 'prop':{
      const r=expr(e.a,env);
      if(!r.ok)early=r;
      return r;
     }
     case 'logic':{
      const a=expr(e.a,env);
      return !a.ok||(a.value===0n)===(e.op==='and')?a:expr(e.b,env);
     }
     case 'binary':{
      const a=expr(e.a,env);
      if(early)return early;
      if(e.op==='??')return a.ok?a:expr(e.b,env);
      if(!a.ok)return a;
      const b=expr(e.b,env);
      line=e.line;
      if(!b.ok)return b;
      const out=calc(a.value,b.value,e.op,line);
      // Bound compiler-time products even between intermediate stores.
      if(bound&&out.ok&&(out.value>=bound||out.value<=-bound))stop('HostLimit',line);
      if(M)M.steps+=effort(a.value,b.value,e.op,out);
      return e.op==='/'||e.op==='%'?stuck(out,e):out;
     }
     case 'record':{
      const values=[];
      for(const a of e.args){const r=expr(a,env);if(!r.ok)return r;const m=miss(e.fits?.[values.length],r.value,e.line);if(m)return m;values.push(r.value)}
      return ok(values);
     }
     case 'call':{
      if(e.name==='finite_int'){
       const r=FP.invoke(e.args[0],n=>env.get(n).value,e.line);
       if(!r.ok&&['NumberFormatError','DivideByZeroError'].includes(r.code))return {...r,code:r.code.slice(0,-5)};
       return r;
      }
      if(M)M.steps++;
      if(e.name==='error')return stuck(bad(e.tag||e.args[0].name,e.line),e);
      const xs=[];
      for(const a of e.args){
       const r=expr(a,env);
       if(!r.ok)return r;
       xs.push(r.value);
      }
      line=e.line;
      if(M){if(['min','max','bits','sbits'].includes(e.name))M.steps+=Math.max(...xs.map(long));if(e.name==='write_int')M.steps+=long(xs[0])**2;if(e.name==='parse_int')M.steps+=xs[0].length**2}
      if(Object.hasOwn(IO.ops,e.name)){
       const out=IO.invoke(e.name,xs,line,opts);
       if(!out.ok&&['NumberFormatError','DivideByZeroError'].includes(out.code))return {...out,code:out.code.slice(0,-5)};
       return out;
      }
      switch(e.name){
       case 'parse_int':return parseIntBytes(xs[0],line);
       case 'read_byte':return readByte(line);
       case 'write_int':{
        try{
         if(typeof opts.writeInt==='function'&&opts.writeInt(xs[0])===true)return ok(xs[0]);
        }catch{}
        return bad('WriteError',line,'The output sink rejected the value.');
       }
       case 'len':return ok(BigInt(space(xs[0])));
       case 'min':case 'max':return calc(xs[0],xs[1],e.name,line);
       case 'bits':case 'sbits':{
        const v=xs[0],payload=v<0n?~v:v;
        if(payload===0n)return ok(1n);
        return ok(BigInt(payload.toString(2).length)+(v<0n||e.name==='sbits'?1n:0n));
       }
       default:{
        const helper=defs.get(e.name);
        if(!helper||helper===fn&&!fn.deep)stop('Internal',line,'Invalid helper call.');
        const m=enter(e,xs,helper);if(m)return m;
        if(M&&opts.memoCall)return halt(opts.memoCall(helper,xs,()=>call(helper,xs)));
        return halt(call(helper,xs));
       }
      }
     }
     default:stop('Internal',line,'Unknown expression.');
    }
   }
   // A scalar update with two leaves needs no intermediate result wrappers.
   // Calls, indexing and division still use expr. Never skip observers, fit
   // checks, declared domains or exact BigInt arithmetic.
   function scalarStore(s,env){
    const e=s.e;
    if(e.k!=='binary'||(e.op!=='+'&&e.op!=='-'&&e.op!=='*'))return false;
    const lhs=e.a,rhs=e.b;
    if((lhs.k!=='name'&&lhs.k!=='num')||(rhs.k!=='name'&&rhs.k!=='num'))return false;
    const target=s.k==='set'?env.get(s.name):null;
    const a=lhs.k==='num'?integer(lhs.v,lhs.line):
      target&&s.name===lhs.name?target.value:env.get(lhs.name).value;
    const b=rhs.k==='num'?integer(rhs.v,rhs.line):env.get(rhs.name).value;
    line=e.line;
    const v=e.op==='+'?a+b:e.op==='-'?a-b:a*b;
    if(target)target.value=qualifier(target.decl,v,s.line);
    else env.set(s.name,{decl:s,value:qualifier(s,v,s.line)});
    return true;
   }
   function block(stmts,env){
    for(const s of stmts){
     line=s.line;
     if(optimizeRC&&!early&&!s.fit&&!s.rc&&(s.k==='set'||s.k==='let'||s.k==='var')&&scalarStore(s,env))continue;
     if(opts.statement)opts.statement(s,fn,env);
     if(s.k==='rcDrop'){drop(env.get(s.name));continue}
     if(s.k==='rcDup'||s.k==='rcMove'){
      const from=env.get(s.from),cell={decl:s,value:from.value,room:s.room,rc:from.rc};
      if(s.k==='rcMove'){from.value=null;from.rc=null;if(stats)stats.moves++}
      else{cell.rc.refs++;if(stats)stats.duplicates++}
      env.set(s.name,cell);env.roots.push(cell);continue;
     }
     if(s.rc){
      const v=expr(s.e,env);if(!v.ok)return v;
      const cell={decl:s,value:s.grows?[]:Array(s.exact).fill(v.value),room:s.grows&&s.exact,rc:{refs:1}};
      env.set(s.name,cell);env.roots.push(cell);if(stats)stats.allocations++;continue;
     }
     if(M&&!['let','var','set','put','array'].includes(s.k))M.steps++;
     if(s.k==='recur'||(s.k==='return'&&s.e.k==='call'&&s.e.name===fn.name)){
      const again=[];
      for(const a of s.e.args){
       const v=expr(a,env);
       if(!v.ok)return v;
       again.push(v.value);
      }
      {const m=admit(s.e,again);if(m)return m}
      if(opts.trip&&opts.trip(s,env,fn))stop('FuelExhausted',s.line);
      if(fn.service)transition(s.line);
      return {again};
     }
     if(s.k==='for'){
      const watch=opts.trip;
      const xs=s.from?env.get(s.from).value:null;
      const count=xs?xs.length:s.count;
      for(let i=0;i<count;i++){
       if(watch&&watch(s,env,fn))stop('FuelExhausted',s.line);
       const inner=scope(env);if(M)M.steps++;
       inner.set(s.name,{value:xs?BigInt(env.get(s.from).value[i]):BigInt(s.start)+BigInt(i)});
       if(opts.saw)opts.saw(s,inner.get(s.name).value,fn);
       const reply=block(s.body,inner);leave(inner);
       if(reply)return reply;
      }
      continue;
     }
     if(s.k==='forever'||s.k==='while'){
      for(;;){
       if(s.k==='while'){
        const test=expr(s.e,env);
        if(!test.ok)return test;
        if(!test.value)break;
       }
       // The halting machine observes each trip and may end the run.
       if(opts.trip&&opts.trip(s,env,fn))stop('FuelExhausted',s.line);
       if(opts.saw&&s.counter)opts.saw(s.counter,env.get(s.counter.name).value,fn);
       if(fn.service)transition(s.line);
       if(M)M.steps++;
       const inner=scope(env),reply=block(s.body,inner);leave(inner);
       if(reply)return reply;
      }
      continue;
     }
     const r=s.e?expr(s.e,env):ok(s.text);
     if(early)return early;
     if(s.k==='match'){
      const arm=s.arms.find(a=>r.ok?a.tag==='Ok':a.tag===r.code||a.tag==='_');
      if(!arm)stop('Internal',s.line,'Missing error handler.');
      const inner=scope(env);
      if(r.ok)inner.set(arm.name,{value:r.value});
      const reply=block(arm.body,inner);leave(inner);
      if(reply)return reply;
      continue;
     }
     if(!r.ok)return r;
     if(s.fit){const m=miss(s.fit,r.value,s.line);if(m)return m}
     switch(s.k){
      case 'return':return ok(fn.fields?r.value.map((v,i)=>qualifier(fn.fields[i],v,s.line)):qualifier(fn,r.value,s.line));
      case 'unpack':s.names.forEach((name,i)=>env.set(name,store(env,{decl:s,value:r.value[i]})));break;
      case 'print':{
       const text=String(r.value);if(M&&typeof r.value==='bigint')M.steps+=long(r.value)**2;
       if(opts.writeLine)try{opts.writeLine(text)}catch{stop('WriteError',s.line,'The output stream failed.')}
       break;
      }
      case 'if':{
       if(s.guard!==undefined&&r.value&&opts.visit)opts.visit({site:s.guard},fn);
       if(s.auto&&r.value&&opts.handled)opts.handled({handled:s.auto.n},fn);
       const inner=scope(env),reply=block(r.value?s.yes:s.no,inner);leave(inner);
       if(reply)return reply;
       break;
      }
      case 'let':case 'var':
       env.set(s.name,store(env,{decl:s,value:qualifier(s,r.value,s.line)}));if(opts.saw&&!s.counts)opts.saw(s,r.value,fn);
       break;
      case 'array':if(opts.put)opts.put(r.value);{const cell=store(env,{decl:s,value:s.blank?Object.assign([],{room:s.exact}):Array(s.exact).fill(r.value)});if(M||opts.saw){cell.fn=fn;owners.set(cell.value,cell)}env.set(s.name,cell)}if(opts.saw&&!s.blank)opts.saw(s,r.value,fn);break;
      case 'put':{
       const i=expr(s.index,env),target=env.get(s.name),xs=target.value;
       if(!i.ok)return i;
       if(i.value<0n||i.value>=(s.at.top?env.get(s.at.top).value:BigInt(target.room||space(xs))))return stuck(bad('OutOfBounds',s.line),s.at);
       if(opts.visit)opts.visit(s.at,fn);
       if(M){const n=long(r.value),c=owners.get(xs),d=n-long(xs[i.value]??null);M.steps+=n;if(c)c.words+=d;claimed(d)}
       if(s.release)for(const name of s.release)drop(env.get(name));
       if(target.rc)writable(target);
       target.value[i.value]=r.value;if(opts.put)opts.put(r.value);if(opts.saw){const c=owners.get(xs);if(c)opts.saw(c.decl,r.value,c.fn,true)}break;
      }
      case 'set':{
       const cell=env.get(s.name);
       cell.value=qualifier(cell.decl,r.value,s.line);if(M){const n=long(r.value);M.steps+=n;if(cell.words!==undefined){claimed(n-cell.words);cell.words=n}}
       if(opts.saw&&!cell.decl.counts)opts.saw(cell.decl,r.value,fn);
       break;
      }
      default:stop('Internal',s.line,'Unknown statement.');
     }
    }
    return null;
   }
   /* The same as expr and block for the parts with a call to this function. Such a call
      is handed to the loop above. What it returns takes its place, and expr and block do
      the rest, so there is one meaning for each form. */
   const known=(value,line)=>({k:'known',value,line});
   function* slowExpr(e,env){
    if(!within(e,fn.name))return expr(e,env);
    const {k,line:at}=e;
    if(k==='prop'){const r=yield* slowExpr(e.a,env);if(!r.ok)early=r;return r}
    if(k==='logic'){const a=yield* slowExpr(e.a,env);return !a.ok||(a.value===0n)===(e.op==='and')?a:yield* slowExpr(e.b,env)}
    if(k==='index'){const i=yield* slowExpr(e.index,env);return i.ok?expr({...e,index:known(i.value,at)},env):i}
    if(k==='binary'){
     const a=yield* slowExpr(e.a,env);if(early)return early;
     if(e.op==='??')return a.ok?a:yield* slowExpr(e.b,env);
     if(!a.ok)return a;
     const b=yield* slowExpr(e.b,env);if(!b.ok)return b;
     return expr({...e,a:known(a.value,at),b:known(b.value,at)},env);
    }
    const xs=[];for(const a of e.args){const r=yield* slowExpr(a,env);if(!r.ok)return r;xs.push(r.value)}
    if(k!=='call'||e.name!==fn.name)return expr({...e,args:xs.map(x=>known(x,at))},env);
    line=at;const m=enter(e,xs,fn);if(m)return m;
    return halt(yield xs);
   }
   function* slow(stmts,env){
    for(const s of stmts){
     if(!within(s,fn.name)){const reply=block([s],env);if(reply)return reply;continue}
     line=s.line;const {k}=s;
     if(opts.statement)opts.statement(s,fn,env);
     if(k==='for'){
      const xs=s.from?env.get(s.from).value:null,count=xs?xs.length:s.count;
      for(let i=0;i<count;i++){
       if(opts.trip&&opts.trip(s,env,fn))stop('FuelExhausted',s.line);
       if(M)M.steps++;const inner=scope(env);inner.set(s.name,{value:xs?BigInt(xs[i]):BigInt(s.start)+BigInt(i)});const reply=yield* slow(s.body,inner);leave(inner);if(reply)return reply;
      }
      continue;
     }
     if(k==='forever'||k==='while'){
      for(;;){
       if(k==='while'){const test=yield* slowExpr(s.e,env);if(!test.ok)return test;if(!test.value)break}
       if(opts.trip&&opts.trip(s,env,fn))stop('FuelExhausted',s.line);
       if(fn.service)transition(s.line);
       if(M)M.steps++;const inner=scope(env),reply=yield* slow(s.body,inner);leave(inner);if(reply)return reply;
      }
      continue;
     }
     if(k==='return'&&s.e.k==='call'&&s.e.name===fn.name){
      const xs=[];for(const a of s.e.args){const r=yield* slowExpr(a,env);if(!r.ok)return r;xs.push(r.value)}
      return block([{...s,e:{...s.e,args:xs.map(x=>known(x,s.line))}}],env);
     }
     const r=yield* slowExpr(s.e,env);if(early)return early;
     if(k==='match'){
      const arm=s.arms.find(a=>r.ok?a.tag==='Ok':a.tag===r.code||a.tag==='_');if(!arm)stop('Internal',s.line,'Missing error handler.');
      const own=scope(env);if(r.ok)own.set(arm.name,{value:r.value});if(M)M.steps++;
      const reply=yield* slow(arm.body,own);leave(own);if(reply)return reply;continue;
     }
     if(!r.ok)return r;
     const t={...s,e:known(r.value,s.line)};
     if(k==='if'){
      block([{...t,yes:[],no:[]}],env);
      const inner=scope(env),reply=yield* slow(r.value?s.yes:s.no,inner);leave(inner);if(reply)return reply;continue;
     }
     if(k==='put'){const i=yield* slowExpr(s.index,env);if(!i.ok)return i;t.index=known(i.value,s.line)}
     const reply=block([t],env);if(reply)return reply;
    }
    return null;
   }
   // Restart tail calls in the same JS stack frame.
   const open=inputs=>{
    const env=scope();
    fn.params.forEach((p,i)=>env.set(p.name,{decl:p,value:qualifier(p,inputs[i],fn.line)}));
    // The arguments of a call take memory, those of the whole program do not.
    if(M&&(fn!==main||M.begun)){const cell={words:1+inputs.reduce((s,x)=>s+(typeof x==='bigint'?long(x):1),0)};env.mine.push(cell);claimed(cell.words)}
    if(M)M.begun=true;
    const before=M?.steps;
    for(const s of fn.requires||[])if(!expr(s.e,env).value)stop('Invalid',s.line,'The inputs violate this requirement.');
    if(M)M.steps=before;
    if(fn===main)for(const j of fn.pacts||[])if(j.pre&&!roomy(j,inputs))stop('Invalid',fn.line,'The lists have no room for what this function appends.');
    return env;
   };
   const ends=reply=>{
    if(!reply)stop('Internal',fn.line,'Function reached the end without returning.');
    return !reply.again;
   };
   return {
    run(inputs){const old=early;early=null;for(;;){const env=open(inputs),reply=executeBody(env);leave(env);if(ends(reply)){early=old;return reply}inputs=reply.again}},
    *slow(inputs){const old=early;early=null;for(;;){const env=open(inputs),reply=yield* slow(fn.body,env);leave(env);if(ends(reply)){early=old;return reply}inputs=reply.again}}
   };
  }
  return call(main,main.params.map((p,i)=>input(p,args[i],main.line)));
 }catch(err){
  if(err instanceof Stop)return err.result;
  if(err instanceof RangeError)return bad('HostLimit',line,'The JavaScript host reached a resource limit.');
  return bad('Internal',line,'The host could not finish this request.');
 }
}
return Object.freeze({execute,readArgs});
})();
if(typeof module!=='undefined')module.exports=ExactVM;
