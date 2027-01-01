// The source checker calls prepare before inferring types, then validates the
// transformed loop including all parameter contracts and every temporary.
const Termination=(()=>{
'use strict';
const flip={'<':'>','<=':'>=','>':'<','>=':'<=','==':'==','!=':'!='};
const invert={'<':'>=','<=':'>','>':'<=','>=':'<','==':'!=','!=':'=='};
const num=(v,line)=>({k:'num',line,v}),ref=(name,line)=>({k:'name',name,line});
const bin=(a,op,b,line)=>({k:'binary',op,a,b,line});
function normalized(t,choose){
 if(t.k!=='binary'||!Object.hasOwn(flip,t.op))return null;
 if(t.a.k==='name'&&choose(t.a.name))return {a:t.a,b:t.b,op:t.op};
 if(t.b.k==='name'&&choose(t.b.name))return {a:t.b,b:t.a,op:flip[t.op]};
 return null;
}
function change(e,id){
 if(e?.k!=='binary'||!['+','-'].includes(e.op))return 0n;
 if(e.a.k==='name'&&e.a.name===id&&e.b.k==='num')return e.op==='+'?e.b.v:-e.b.v;
 if(e.op==='+'&&e.b.k==='name'&&e.b.name===id&&e.a.k==='num')return e.a.v;
 return 0n;
}
// While the test holds the variable is nonzero, so both updates strictly
// shrink its magnitude, a natural number:
//   |e % v| < |v| for every integer e, and |v / k| < |v| for k >= 2.
// A test such as v != 5 is excluded because v can settle at zero.
function shrinks(e,id){
 if(e?.k!=='binary')return null;
 if(e.op==='%'&&e.b.k==='name'&&e.b.name===id)return 'remainder';
 if(e.op==='/'&&e.a.k==='name'&&e.a.name===id&&e.b.k==='num'&&e.b.v>=2n)return 'quotient';
 return null;
}
const excludesZero=(op,limit)=>typeof limit==='bigint'&&
 (op==='!='?limit===0n:op==='>'?limit>=0n:op==='>='?limit>0n:op==='<'?limit<=0n:op==='<='?limit<0n:false);
const magnitude=(variable,kind)=>'The magnitude |'+variable+'| strictly decreases. Each step keeps a '+kind+
 (kind==='remainder'?' smaller than its nonzero divisor.':' by a literal of at least two.');
const distance=(variable,op,limit,step)=>{
 const above=op==='>'||op==='>=',inclusive=op.includes('=');
 const diff=above?variable+' − ('+limit+')':'('+limit+') − '+variable;
 if(limit===0n&&!inclusive&&step===-1n)return variable+' is positive whenever execution continues. Each step subtracts one, so it reaches zero.';
 return 'The distance max(0, '+diff+(inclusive?' + 1':'')+') decreases on every step until the stopping condition holds.';
};
function rank(op,d,lo,hi,limit){
 if((op==='>'||op==='>=')&&d<0n)return op;
 if((op==='<'||op==='<=')&&d>0n)return op;
 if(op==='!='&&typeof limit==='bigint'){
  if(lo!=null&&lo>=limit&&d===-1n)return '>';
  if(hi!=null&&hi<=limit&&d===1n)return '<';
 }
 return null;
}
// A requirement between inputs: arithmetic over integer parameters and lengths.
const compared=new Set(['<','<=','>','>=','==','!=']);
function relational(f,e){
 let names=0;
 const legal=e=>{
  if(e.k==='num')return true;
  if(e.k==='name'){names++;return f.params.some(p=>p.name===e.name&&p.type==='int')}
  if(e.k==='call'&&e.name==='len'&&e.args.length===1&&e.args[0].k==='name'){
   names++;return f.params.some(p=>p.name===e.args[0].name&&p.type!=='int');
  }
  return e.k==='binary'&&['+','-','*'].includes(e.op)&&legal(e.a)&&legal(e.b);
 };
 return e.k==='binary'&&compared.has(e.op)&&legal(e.a)&&legal(e.b)&&names>0;
}
/* The condition of a somehalt or splithalt function. It is no requirement: every
   input is still allowed. Only the halting machine reads it. */
function condition(f,e,line,fail){
 const legal=e=>{
  if(e.k==='num')return true;
  if(e.k==='name')return f.params.some(p=>p.name===e.name&&p.type==='int');
  if(e.k==='call')return e.name==='len'&&e.args.length===1&&e.args[0].k==='name'&&f.params.some(p=>p.name===e.args[0].name&&p.type!=='int');
  if(e.k!=='binary')return false;
  return ['+','-','*'].includes(e.op)&&legal(e.a)&&legal(e.b)||e.op==='%'&&legal(e.a)&&e.b.k==='num'&&e.b.v>0n;
 };
 const fits=e=>e.k==='logic'?fits(e.a)&&fits(e.b):e.k==='binary'&&compared.has(e.op)&&legal(e.a)&&legal(e.b);
 if(!fits(e))fail('Contract',line,'After when, compare integer inputs, lengths and literals using +, -, * and a remainder such as n % 2.');
 f.when=f.when?{k:'logic',op:'and',line,a:f.when,b:e}:e;
}
function requires(f,fail){
 f.requires=[];f.when=null;
 while(f.body[0]?.k==='require'){
  const {e,line,when}=f.body.shift();
  if(when){condition(f,e,line,fail);continue}
  const c=normalized(e,()=>true);
  if(!c||c.b.k!=='num'||c.op==='!='&&c.b.v!==0n&&f.mode!=='forever'){
   if(f.mode==='forever'||!relational(f,e))
    fail('Contract',line,'Compare integer parameters, lengths and literals using +, - and *.');
   f.requires.push({e,line});
   f.proofs.push('Input contract · Line '+line+' relates inputs. Check at the boundary or prove at the call site.');
   continue;
  }
  const p=f.params.find(x=>x.name===c.a.name);
  if(!p||p.type!=='int')fail('Contract',line,'Only integer parameters can be constrained here.');
  const k=c.b.v;
  let lo=p.floor??p.domain?.[0],hi=p.ceiling??p.domain?.[1];
  if(c.op==='!='){
   if(k!==0n)fail('Contract',line,'Use != 0 for a nonzero constraint.');
   p.nonzero=true;
  }
  if(['>','>=','=='].includes(c.op)){
   const x=k+(c.op==='>'?1n:0n);
   if(lo===undefined||lo<x)lo=x;
   p.floor=lo;
  }
  if(['<','<=','=='].includes(c.op)){
   const x=k-(c.op==='<'?1n:0n);
   if(hi===undefined||hi>x)hi=x;
   p.ceiling=hi;
  }
  if((lo!==undefined&&hi!==undefined&&lo>hi)||(p.nonzero&&lo===0n&&hi===0n))
   fail('Contract',line,'These input requirements have no solution.');
  f.proofs.push('Input contract · '+p.name+' '+c.op+' '+k+'. Check at the boundary or prove at the call site.');
 }
 if(!f.body.length)fail('MissingReturn',f.line,'A requirement alone does not provide a result.');
}
function pure(e){
 return e.k==='record'?e.args.every(pure):e.k==='num'||e.k==='name'||(e.k==='binary'&&e.op!=='??'&&pure(e.a)&&pure(e.b));
}
function copyExpr(e,names){
 if(e.k==='record')return {...e,args:e.args.map(x=>copyExpr(x,names))};
 if(e.k==='name')return {...e,name:names.get(e.name)??e.name};
 if(e.k==='binary')return {...e,a:copyExpr(e.a,names),b:copyExpr(e.b,names)};
 return {...e};
}
const always=line=>({k:'binary',op:'==',line,a:num(0n,line),b:num(0n,line)});
const negate=e=>e.k==='logic'?{...e,op:e.op==='and'?'or':'and',a:negate(e.a),b:negate(e.b)}:{...e,op:invert[e.op]};
// Copy statements or expressions, giving some variables another name.
function rename(x,names){
 if(Array.isArray(x))return x.map(y=>rename(y,names));
 if(!x||typeof x!=='object')return x;
 const out={};
 // What a call needs is written with the names of the function that is called.
 for(const k of Object.keys(x))out[k]=k==='need'?{...x.need}:rename(x[k],names);
 if(x.k==='name'&&names.has(x.name))out.name=names.get(x.name);
 return out;
}
const ends=body=>{const s=body.at(-1);return !!s&&(['return','forever'].includes(s.k)||s.k==='if'&&ends(s.yes)&&ends(s.no)||s.k==='match'&&s.arms.every(a=>ends(a.body)))};
/* Any function whose self-calls are its last action is a loop over its
   parameters. Leading base cases become the loop test.
   With skeleton, a self-call inside a sum, difference or product counts too.
   Only the calls matter for halting, so each trip follows any one of them. */
function tailed(f,skeleton=false){
 const self=e=>e?.k==='call'&&e.name===f.name,uses=x=>mentions([].concat(x),f.name);
 if(!uses(f.body)||f.fields||f.maybe||f.type!=='int')return false;
 const names=new Map();f.params.forEach((p,i)=>{if(p.type==='int')names.set(p.name,'$arg'+i)});
 let size=0,serial=0;const no=Symbol();
 const again=(call,line)=>{
  if(call.args.length!==f.params.length||call.args.some(a=>inside(a,self)))throw no;
  const at=serial++,out=[],put=[];
  call.args.forEach((a,i)=>{
   const p=f.params[i];
   if(p.type!=='int'){if(a.k!=='name'||a.name!==p.name)throw no;return}
   if(a.k==='name'&&a.name===p.name)return;
   out.push({k:'let',type:'int',line,name:'$next'+at+'_'+i,e:rename(a,names)});
   put.push({k:'set',line,name:'$arg'+i,e:ref('$next'+at+'_'+i,line)});
  });
  return [...out,...put];
 };
 const gather=(e,out,side)=>{   // self-calls joined by operators that cannot fail
  if(self(e)){out.push(e);return}
  if(!inside(e,self)){side.push(e);return}
  if(e.k==='binary'&&'+-*'.includes(e.op)){gather(e.a,out,side);gather(e.b,out,side)}
  else if(e.k==='call'&&['min','max'].includes(e.name))e.args.forEach(a=>gather(a,out,side));
  else throw no;
 };
 function tail(body){
  const out=[];
  for(let i=0;i<body.length;i++){
   const s=body[i];if(++size>400)throw no;
   if(s.k==='return'){
    if(self(s.e))out.push(...again(s.e,s.line));
    else if(inside(s.e,self)){
     if(!skeleton)throw no;
     const found=[],side=[];gather(s.e,found,side);
     // What else is computed must still be safe.
     for(const e of side)out.push({k:'let',type:'int',line:s.line,name:'$side'+serial++,e:rename(e,names)});
     out.push(...found.slice(0,-1).reduceRight((rest,c)=>[{k:'if',line:s.line,e:bin({k:'any',line:s.line},'==',num(0n,s.line),s.line),yes:again(c,s.line),no:rest}],again(found.at(-1),s.line)));
    }else out.push(rename(s,names));
    return out;
   }
   if(s.k==='if'&&(uses(s.yes)||uses(s.no))){
    if(inside(s.e,self))throw no;
    const rest=body.slice(i+1),join=b=>tail(ends(b)?b:[...b,...rest]);
    out.push({...s,e:rename(s.e,names),yes:join(s.yes),no:join(s.no)});return out;
   }
   if(uses(s))throw no;
   out.push(rename(s,names));
  }
  return out;
 }
 const plain=e=>!inside(e,x=>!['num','name','binary','logic'].includes(x.k)&&!(x.k==='call'&&x.name==='len'));
 try{
  const line=f.line,init=f.params.flatMap((p,i)=>p.type==='int'?[{...p,original:p.name,k:'var',line,name:'$arg'+i,e:ref(p.name,line)}]:[]);
  let rest=f.body,test=null;const bases=[];
  while(rest[0]?.k==='if'&&plain(rest[0].e)){
   const s=rest[0];
   if(ends(s.yes)&&!uses(s.yes)){bases.push([s.e,s.yes]);rest=[...s.no,...rest.slice(1)]}
   else if(s.no.length&&ends(s.no)&&!uses(s.no)){bases.push([negate(s.e),s.no]);rest=[...s.yes,...rest.slice(1)]}
   else break;
  }
  for(const [e] of bases)test=test?{k:'logic',op:'and',line:e.line,a:test,b:negate(e)}:negate(e);
  const done=bases.reduceRight((after,[e,yes])=>after?[{k:'if',line:e.line,e:rename(e,names),yes:rename(yes,names),no:after}]:rename(yes,names),null)||[{k:'return',line,e:num(0n,line)}];
  f.body=[...init,{k:'while',self:true,line:test?.line??line,e:test?rename(test,names):always(line),body:tail(rest)},...done];
 }catch(e){if(e===no)return false;throw e}
 f.proofs.push('Recursion · Every self-call is the last action, so the calls are one loop over the parameters.');
 return true;
}
// An endless loop is a loop whose test always holds. The return is never reached.
const plainLoops=body=>body.flatMap(s=>{
 const t={...s};
 for(const k of ['body','yes','no'])if(s[k])t[k]=plainLoops(s[k]);
 if(s.arms)t.arms=s.arms.map(a=>({...a,body:plainLoops(a.body)}));
 return s.k==='forever'?[{...t,k:'while',e:always(s.line)},{k:'return',line:s.line,e:num(0n,s.line)}]:[t];
});
/* For the halting question every loop must earn its own proof, and a program
   may contain loops that have none. */
function probe(f,fail){
 f.assertions=[];
 const promised=[];
 while(f.body[0]?.k==='ensure')promised.push(f.body.shift());
 f.skeleton=false;
 const loops=body=>body.flatMap(s=>[...(s.k==='while'||s.k==='forever'?[s]:[]),...[s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)].flatMap(b=>b?loops(b):[])]);
 const written=new Set(loops(f.body).map(s=>s.line));
 if(mentions(f.body,f.name)){
  const before=f.proofs.length;let kept=false;
  f.mode='open';
  if(!f.strict)try{single(f,fail,false)}catch(e){if(!e?.diagnostic)throw e}
  f.mode='finite';f.proofs.length=before;
  if(mentions(f.body,f.name)&&!tailed(f)){
   kept=tailed(f,true);
   // Any other shape keeps its calls. Then a call may use what the function ensures.
   if(!kept){f.probe.kept=true;f.assertions=promised}
   f.skeleton=true;
  }
  f.proofs.length=before;
 }
 f.body=plainLoops(f.body);
 for(const s of loops(f.body))if(!written.has(s.line))s.self=true;   // the recursion itself
 for(const s of f.body)delete s.lowered;
 // A recursive call may leave the inputs that the condition is about, so it belongs to the case.
 if(f.probe.under){const e=f.probe.under==='when'?f.when:negate(f.when);f.requires.push({e,line:0});f.probe.cell=[e,...f.probe.cell]}
 f.requires.push(...f.probe.given);f.params.push(...f.probe.ghosts);
}
function prepare(f,fail,optimize=true){
 f.proofs=[];
 requires(f,fail);
 if(f.probe)return probe(f,fail);
 if(f.requires.length&&mentions(f.body,f.name))
  fail('Contract',f.requires[0].line,'A recursive function can only constrain each parameter by literals.');
 f.assertions=[];
 while(f.body[0]?.k==='ensure')f.assertions.push(f.body.shift());
 if(!f.body.length)fail('MissingReturn',f.line,'Missing implementation after contract.');
 if(f.mode==='forever')return;
 const before=f.proofs.length;
 try{if(f.strict&&mentions(f.body,f.name))fail('Unbounded',f.line,'The recursion keeps its own order.');single(f,fail,optimize)}catch(e){
  f.proofs.length=before;
  if((f.strict||!window(f))&&!(f.mode==='finite'&&tailed(f))&&f.mode==='finite')throw e;
  return;
 }
 if(f.mode==='finite'&&mentions(f.body,f.name)&&(f.strict||!window(f)))tailed(f);
}
const inside=(e,test)=>!!e&&(test(e)||inside(e.a,test)||inside(e.b,test)||inside(e.index,test)||!!e.args?.some(x=>inside(x,test)));
const mentions=(body,name)=>body.some(s=>inside(s.e,e=>e.k==='call'&&e.name===name)||mentions(s.body||[],name)||mentions(s.yes||[],name)||mentions(s.no||[],name));
/* f(n) built from f(n-1), ..., f(n-C) after base cases that cover every
   smaller n it can reach. Keep the last C answers and count up to n. The
   checker then proves the loop like any other source. */
function window(f){
 if(f.mode!=='finite'||f.unit||f.maybe||f.params.some(p=>p.type!=='int'))return false;
 const self=e=>e.k==='call'&&e.name===f.name,known=new Set(['min','max','bits','sbits']);
 const quiet=e=>!inside(e,x=>!['num','name','binary'].includes(x.k)&&!(x.k==='call'&&(known.has(x.name)||self(x))));
 const bases=[],kept=[];let rest=f.body;
 while(rest[0]?.k==='if'){
  const s=rest[0];
  if(s.yes.length!==1||s.yes[0].k!=='return')break;
  bases.push(s);kept.push({...s,no:[]});
  rest=[...s.no,...rest.slice(1)];
 }
 const last=rest.at(-1),lets=rest.slice(0,-1);
 if(!bases.length||last?.k!=='return'||!lets.every(s=>s.k==='let')||![...lets,last].every(s=>quiet(s.e)))return false;
 const found=[];
 for(const s of [...lets,last])inside(s.e,e=>{if(self(e))found.push(e);return false});
 if(!found.length||found.some(c=>c.args.length!==f.params.length))return false;
 const at=f.params.findIndex(p=>bases.every(s=>normalized(s.e,n=>n===p.name)?.b.k==='num')),p=f.params[at];
 if(!p)return false;
 const steps=found.map(c=>-change(c.args[at],p.name));
 if(steps.some(d=>d<1n||d>16n)||found.some(c=>c.args.some((x,i)=>i!==at&&!(x.k==='name'&&x.name===f.params[i].name))))return false;
 const span=steps.reduce((a,b)=>a>b?a:b),floor=[p.floor,p.domain?.[0]].filter(x=>x!==undefined).reduce((a,b)=>a===undefined||b>a?b:a,undefined);
 // Below 'under' some base case always answers. Beyond it only single values.
 let under,single=new Set();
 for(const s of bases){
  const c=normalized(s.e,()=>true),k=c.b.v;
  if(!quiet(s.yes[0].e)||inside(s.yes[0].e,self))return false;
  if(c.op==='<'||c.op==='<='){const u=c.op==='<'?k:k+1n;if(under===undefined||u>under)under=u}
  else if(c.op==='==')single.add(k);else return false;
 }
 let start=under===undefined?floor:floor===undefined||under>floor?under:floor;
 if(start===undefined)return false;
 while(single.has(start))start++;
 if([...single].some(k=>k>start)||floor!==undefined&&start-span<floor)return false;
 const base=v=>bases.find(s=>{const c=normalized(s.e,()=>true),k=c.b.v;return c.op==='<'?v<k:c.op==='<='?v<=k:v===k})?.yes[0].e;
 const line=last.line,C=Number(span),slot=j=>'$back'+j,put=(e,to)=>swap(e,x=>x.k==='name'&&x.name===p.name?to:self(x)?ref(slot(Number(-change(x.args[at],p.name))),x.line):null);
 const values=[];
 for(let j=1;j<=C;j++){
  const v=start-BigInt(j),e=base(v);if(!e)return false;
  values.push({k:'var',type:'int',domain:f.domain,nonzero:f.nonzero,original:f.name,name:slot(j),line,e:put(e,num(v,line))});
 }
 const i=ref('$at',line),body=lets.map(s=>({...s,e:put(s.e,i)}));
 body.push({k:'let',type:'int',name:'$now',line,e:put(last.e,i)});
 for(let j=C;j>1;j--)body.push({k:'set',name:slot(j),line,e:ref(slot(j-1),line)});
 body.push({k:'set',name:slot(1),line,e:ref('$now',line)},{k:'set',name:'$at',line,e:bin(i,'+',num(1n,line),line)});
 f.body=[...kept,...values,{k:'var',type:'int',name:'$at',line,e:num(start,line)},
  {k:'while',line,e:bin(i,'<=',ref(p.name,line),line),body},{k:'return',line,e:ref(slot(1),line)}];
 f.proofs.push('Recursion · Every call lowers '+p.name+' by 1 to '+C+' and the base cases cover all smaller values it can reach. A loop keeps the last '+C+' answer'+(C>1?'s':'')+', so each is computed once.');
 return true;
}
function swap(e,to){
 const x=to(e);if(x)return {...x};
 const out={...e};
 if(e.a)out.a=swap(e.a,to);if(e.b)out.b=swap(e.b,to);
 if(e.args)out.args=e.args.map(a=>swap(a,to));
 return out;
}
function single(f,fail,optimize){
 const first=f.body[0];
 if(f.mode==='open'&&first?.k==='return'&&first.e.k==='call'&&first.e.name===f.name)
  return;
 if(first?.k!=='if'||first.yes.length!==1||first.yes[0].k!=='return')return;
 const second=f.body.length===2&&first.no.length===0?f.body[1]:
              f.body.length===1&&first.no.length===1?first.no[0]:null;
 if(second?.k!=='return')return;
 let base=first.yes[0].e,step=second.e,reverse=false;
 const self=e=>e.k==='call'&&e.name===f.name;
 const recursive=e=>self(e)||(e.k==='binary'&&(self(e.a)||self(e.b)));
 if(recursive(base)){[base,step]=[step,base];reverse=true}
 if(!recursive(step))return;
 const line=step.line;
 let call=step,operand=null,op=null;
 if(!self(step)){
  if(!['+','*'].includes(step.op))fail('Unbounded',line,'Use a tail call or a single sum or product.');
  op=step.op;[call,operand]=self(step.a)?[step.a,step.b]:[step.b,step.a];
 }
 if(call.args.length!==f.params.length)fail('Arity',line,'Provide one argument for each recursive parameter.');
 if(f.params.some(p=>p.type!=='int')||!pure(base)||!call.args.every(pure)||operand&&!pure(operand))
  fail('Unbounded',line,'Only pure scalar tail calls, sums and products are lowered here.');
 const c=normalized(first.e,n=>f.params.some(p=>p.name===n));
 if(!c||c.b.k!=='num')fail('Unbounded',line,'Compare the changing parameter with a fixed threshold.');
 const id=c.a.name,k=c.b.v,i=f.params.findIndex(p=>p.name===id),p=f.params[i];
 let test=reverse?c.op:invert[c.op];
 const d=change(call.args[i],id);
 const proved=rank(test,d,p.floor??p.domain?.[0],p.ceiling??p.domain?.[1],k);
 const shrink=!proved&&excludesZero(test,k)?shrinks(call.args[i],id):null;
 if(f.mode==='finite'&&!proved&&!shrink){
  const msg=test==='!='&&k===0n&&d===-1n?
   'Starting at -1 gives -2, -3 and never zero. Require '+id+' >= 0 or define a base case for every '+id+' <= 0.':
   test==='!='?'A step can skip the exact stopping value. A one-sided base case can cover overshoot.':
   'Every recursive step must move the changing argument toward its stopping condition.';
  fail('Unbounded',line,msg);
 }
 if(proved)test=proved;
 const names=new Map(f.params.map((p,i)=>[p.name,'$arg'+i]));
 const clone=e=>copyExpr(e,names),arg=i=>names.get(f.params[i].name);
 const init=f.params.map((p,i)=>({...p,original:p.name,k:'var',line:f.line,name:arg(i),e:ref(p.name,f.line)}));
 const tmp=call.args.map((e,i)=>({k:'let',type:'int',name:'$next'+i,e:clone(e),line}));
 const write=f.params.map((p,i)=>({k:'set',name:arg(i),e:ref('$next'+i,line),line}));
 let result=clone(base);
 if(operand){
  init.push({k:'var',type:'int',name:'$acc',line,e:num(op==='+'?0n:1n,line)});
  tmp.push({k:'set',name:'$acc',line,e:bin(ref('$acc',line),op,clone(operand),line)});
  result=bin(ref('$acc',line),op,result,line);
 }
 const loop={k:'while',line:first.line,e:bin(ref(arg(i),line),test,num(k,line),line),body:[...tmp,...write],lowered:true};
 f.body=[...init,loop,{k:'return',line:base.line,e:result}];
 if(proved)f.proofs.push('Recursion · '+distance(id,test,k,d));
 else if(shrink)f.proofs.push('Recursion · '+magnitude(id,shrink));
 f.proofs.push('Stack use · One loop replaces the calls. All next arguments use the previous iteration’s values.');
 // Register the shortcut, then let the checker prove the ORIGINAL recurrence
 // including every recursive precondition before installing the replacement.
 if(optimize&&proved&&f.mode==='finite'&&f.params.length===1&&test==='>'&&k===0n&&d===-1n&&
    op==='+'&&operand.k==='name'&&operand.name===id&&base.k==='num'&&base.v===0n){
  const n=ref(id,line);
  const val=bin(bin(n,'*',bin(n,'+',num(1n,line),line),line),'/',num(2n,line),line);
  f.closedForm=[{k:'if',line,e:bin(n,'<=',num(0n,line),line),yes:[{k:'return',line,e:base}],no:[]},{k:'return',line,e:val}];
 }
}
function writes(stmts,name){
 return stmts.reduce((n,s)=>n+Number(s.k==='set'&&s.name===name)+
   (s.body?writes(s.body,name):0)+(s.yes?writes(s.yes,name)+writes(s.no,name):0)+
   (s.arms?s.arms.reduce((a,x)=>a+writes(x.body,name),0):0),0);
}
// A lowered recursion carries its own proof. Otherwise try one variable moving
// toward a fixed bound, then ask for a measure over several variables.
const other=Symbol();
function checkWhile(fn,s,map,fail,related=()=>false){
 if(s.lowered)return null;
 if(s.decreases){
  if(!related())fail('Unbounded',s.line,'No proof was found that every trip lowers '+(s.decreases.length>1?'these measures in dictionary order':'this measure')+' and that '+(s.decreases.length>1?'each has':'it has')+' a floor.');
  fn.proofs.push('Loop · Line '+s.line+'. Every trip lowers the written measure'+(s.decreases.length>1?'s in dictionary order.':'.'));
  try{return simple(fn,s,map,why=>{throw other})}catch(e){if(e!==other)throw e;return null}
 }
 try{return simple(fn,s,map,why=>{if(related())throw other;fail('Unbounded',s.line,why)})}
 catch(e){
  if(e!==other)throw e;
  fn.proofs.push('Loop · Line '+s.line+'. Bounded measures decrease in dictionary order on every path through the body.');
  return null;
 }
}
function simple(fn,s,map,bad){
 // A mandatory conjunct also bounds the full loop. Never replace its
 // condition with the selected conjunct. A break flag can only end it earlier.
 if(s.e.k==='logic' && s.e.op==='and' && s.e.b.k==='binary' &&
    ['<','>','<=','>='].includes(s.e.b.op) && fn.mode==='finite'){
  const copy={...s,e:s.e.b};
  return simple(fn,copy,map,bad);
 }
 const cond=normalized(s.e,name=>map.get(name)?.mutable&&writes(s.body,name)>0);
 if(!cond)bad('Use a changing local compared with a fixed bound.');
 const id=cond.a.name,x=map.get(id),end=cond.b,last=s.body.at(-1);
 // A variable that this body never writes is as fixed as an immutable one.
 const immutable=e=>e.k==='name'&&map.has(e.name)&&(!map.get(e.name).mutable||!writes(s.body,e.name));
 // A sum, difference or product of loop-invariant scalars is invariant.
 // Reject mutable operands written even in one nested branch. Calls and
 // subscripts remain the responsibility of the general proof engine.
 function fixedArithmetic(e){
  if(e.k==='num')return String(e.v);
  if(immutable(e)&&map.get(e.name).v?.t==='int')return e.name;
  if(e.k!=='binary'||!['+','-','*'].includes(e.op))return null;
  const l=fixedArithmetic(e.a),r=fixedArithmetic(e.b);
  return l===null||r===null?null:'('+l+' '+e.op+' '+r+')';
 }
 const limit=end.k==='num'?end.v:immutable(end)?end.name:
  end.k==='call'&&end.name==='len'&&end.args.length===1&&immutable(end.args[0])?'len('+end.args[0].name+')':
  end.k==='binary'?fixedArithmetic(end):null;
 if(limit===null)bad('The stopping bound must be constant throughout the loop.');
 if(writes(s.body,id)!==1||last?.k!=='set'||last.name!==id)
  bad('Update '+id+' once, at the end of every continuing iteration.');
 // The single write is last, so a let bound earlier in this body still
 // reads the value that the loop test saw.
 const source=last.e.k==='name'?s.body.find(x=>x.k==='let'&&x.name===last.e.name)?.e:last.e;
 const shrink=excludesZero(cond.op,limit)?shrinks(source,id):null;
 if(shrink){
  fn.proofs.push('Loop · '+magnitude(id,shrink));
  return {id,shrink};
 }
 const d=change(last.e,id);
 const test=rank(cond.op,d,x.v.lo,x.v.hi,limit);
 if(!test)bad('The step may skip the target or move away from the bound.');
 if(test!==cond.op)s.e=bin(cond.a,test,end,s.line);
 fn.proofs.push('Loop · '+distance(id,test,limit,d));
 return {id,d};
}
return {prepare,checkWhile,writes};
})();
if(typeof module!=='undefined')module.exports=Termination;
