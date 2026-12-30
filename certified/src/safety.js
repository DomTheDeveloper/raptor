/* The safety machine. For each division, remainder and index, for each value that
   has to fit a range or a requirement, and for a whole function, answer one of
     safe      the divisor is not zero, the index is inside, the value fits
     unsafe    the divisor is zero, the index is outside, the value does not fit
     depends   some inputs are safe and some are not, with proof of each
     unknown   this machine cannot tell
   The compiler accepts only safe. The other answers say what to repair.
   fault.js turns the question into one about halting, and halt.js answers it.
   A run of the real program must agree with every example, or this throws. */
const Safety=(()=>{
'use strict';
const node=typeof module!=='undefined'&&module.exports;
const R=node?require('./engine.js'):Raptor,VM=node?require('./vm.js'):ExactVM,Halt=node?require('./halt.js'):Halting;
const Num=node?require('./numbers.js'):Numbers;
const verdicts={halts:'unsafe',never:'safe',depends:'depends',unknown:'unknown'};
const words={
 divide:{safe:'IS NOT ZERO',unsafe:'IS ZERO',depends:'MAY BE ZERO',unknown:'UNKNOWN'},
 index:{safe:'IN BOUNDS',unsafe:'OUT OF BOUNDS',depends:'MAY BE OUT OF BOUNDS',unknown:'UNKNOWN'},
 empty:{safe:'IS NOT EMPTY',unsafe:'IS EMPTY',depends:'MAY BE EMPTY',unknown:'UNKNOWN'},
 full:{safe:'HAS ROOM',unsafe:'IS FULL',depends:'MAY BE FULL',unknown:'UNKNOWN'},
 over:{safe:'CANNOT OVERFLOW',unsafe:'OVERFLOWS',depends:'MAY OVERFLOW',unknown:'UNKNOWN'},
 under:{safe:'CANNOT UNDERFLOW',unsafe:'UNDERFLOWS',depends:'MAY UNDERFLOW',unknown:'UNKNOWN'},
 zero:{safe:'IS NOT ZERO',unsafe:'IS ZERO',depends:'MAY BE ZERO',unknown:'UNKNOWN'},
 need:{safe:'MEETS THE REQUIREMENT',unsafe:'BREAKS THE REQUIREMENT',depends:'MAY BREAK THE REQUIREMENT',unknown:'UNKNOWN'}};
// What happens at a bad site: in an example, and in a sentence about it.
const does={empty:' takes from an empty list in ',full:' runs out of room in ',divide:' divides by zero in ',index:' leaves the array in ',over:' overflows in ',under:' underflows in ',zero:' gives zero in ',need:' breaks the requirement in '};
const being={empty:'It is empty ',full:'It is full ',divide:'It is zero ',index:'It is outside ',over:'It is too large ',under:'It is too small ',zero:'It is zero ',need:'It breaks the requirement '};
const newer=new Set(['over','under','zero','need']);
const codes={empty:'Empty',full:'Capacity',divide:'DivideByZero',index:'OutOfBounds',over:'Overflow',under:'Underflow',zero:'Nonzero',need:'Requirement'};
// What a number from Rust does at the end of its range. It is no error.
const edges={wrap:['NEVER WRAPS','ALWAYS WRAPS','MAY WRAP','It never leaves its type, so nothing wraps around.','It wraps around'],clamp:['NEVER CLAMPED','ALWAYS CLAMPED','MAY BE CLAMPED','It never leaves its type.','It becomes the nearest value that fits']};
const error=code=>code+'Error';
const show=Num.show;
// The source of one site, or its line when lowering has changed the names.
function text(site,lines){
 const s=site.e.grid?'$':show(site.e);
 const t=/[$]|\.\.\./.test(s)?(lines[site.line-1]||'').replace(/#.*$/,'').trim():s,p=site.into;
 return !p?t:p.as?t+' as '+p.as:p.record?t+' into '+p.record:t+' into '+(p.params?p.declaration||'int':(p.original||p.name||'')+': '+p.declaration).replace(/^(\$r\d+\.|: )/,'');
}
/* The reasons of the halting machine, about the rewritten function. There a
   return is a bad operation, and going on forever is any other end. */
const every='Every run comes to a zero divisor or a bad index.',none='No possible path leads to a zero divisor or a bad index.',met='reaches a zero divisor or a bad index';
const reasons=(lines,kinds)=>(why,verdict)=>{
 const all=[...kinds],one=all.every(k=>k==='divide'||k==='index')?[every,none,met]:all.every(k=>newer.has(k))?['Every run comes to a value that does not fit.','No possible path leads to a value that does not fit.','reaches a value that does not fit']:['Every run comes to an operation that goes wrong.','No possible path leads to an operation that goes wrong.','reaches an operation that goes wrong'];
 return told(lines,why,verdict,...one);
};
const told=(lines,why,verdict,every,none,met)=>{
 const loop=n=>/^\s*(while|loop|for|forever|repeat|recursion)\b/.test(lines[n-1]||''),out=[...new Set(why.filter(w=>{const m=/^(?:Line (\d+)\. |The test of the loop on line (\d+) )/.exec(w);return !m||loop(m[1]||m[2])}).map(w=>w
 .replace('No loop can run here without a fixed number of trips, so a return is always reached.',every)
 .replace('For these inputs, no possible path reaches a return.',none)
 .replace('Every path through the function calls it again, so nothing returns.',none)
 .replace(/^At line \d+, nothing that could stop the program ever changes, so it repeats forever\.$/,'A run showed it.')
 .replace(/^It returned 0 after \d+ trips?\.$/,'A run showed it.')
 .replace(/^Every one of them returns before its first trip ends\.$/,every)
 .replace(/^Every one of them returns/,'Every one of them '+met).replace('and each returns within','and each '+met+' within').replace('the run returns','the run '+met).replace('so every one of them returns','so every one of them '+met).replace('Each input either returns','Each input either '+met)
 .replace('rules out every exit','rules out every bad operation').replace('rule out every exit','rule out every bad operation').replace('and none of them returns','and none of them '+met)
 .replace(/^No run gets as far as .*$/,'Every run stops before that.').replace('so nothing returns','so nothing is ever bad').replace('and nothing inside returns','and nothing inside is bad')
 .replace(' and has a floor, so the trips run out',' and has a floor, so the loop ends, and every way out of it is bad').replace('Each has a floor, so the trips run out','Each has a floor, so the loop ends, and every way out of it is bad')))].filter(w=>!(verdict==='safe'&&/^Each call only leads/.test(w)));
 return out.length?out:[verdict==='unsafe'?every:none];
};
/* Two regions that differ in one place, such as b <= -1 and b >= 1, are one: b != 0. */
function merge(xs){
 const out=[...xs];
 for(let i=0;i<out.length;i++)for(let j=i+1;j<out.length;j++){
  const a=out[i],b=out[j];if(!a.cell||!b.cell||a.bare||b.bare||a.cell.length!==b.cell.length)continue;
  const odd=a.cell.filter(c=>!b.cell.some(d=>d.key===c.key)),even=b.cell.filter(c=>!a.cell.some(d=>d.key===c.key)),[p]=odd,[q]=even;
  if(odd.length!==1||even.length!==1)continue;
  let gap=null;
  if(p.term&&p.term.text===q.term?.text&&!p.m&&!q.m){const [l,h]=p.hi!==undefined?[p,q]:[q,p];if(l.hi!==undefined&&h.lo!==undefined&&h.lo-l.hi===2n)gap=p.term.text+' != '+(l.hi+1n)}
  else if(p.above&&q.above&&p.above[0]===q.above[1]&&p.above[1]===q.above[0])gap=[...p.above].sort().join(' != ');
  if(!gap)continue;
  const same=a.cell.filter(c=>c!==p);
  out[i]={...a,when:[...(same.length?[Halt.say(same)]:[]),gap].join(' and ')};out.splice(j,1);j--;
 }
 return out;
}
function decide(source,options={}){
 const {entry,brief}=options;let fns;
 try{source=R.ranged(source);fns=R.compile(source,{optimize:false,entry,risk:true})}
 catch(e){if(!e?.diagnostic)throw e;return {ok:false,code:e.code,line:e.line,message:e.message}}
 const f=fns.at(-1),lines=source.replace(/\r\n/g,'\n').split('\n'),open=[...f.hazards.keys()];
 const reason=reasons(lines,new Set(open.map(n=>f.sites[n].k))),head={ok:true,name:f.name,params:f.params.map(p=>p.name)};
 const call=args=>f.name+'('+R.given(f,args).map(x=>typeof x==='string'?JSON.stringify(x):Array.isArray(x)?'['+x.join(', ')+']':String(x)).join(', ')+')';
 // Run the real function. Each site that was passed and was fine is noted.
 function run(args,trips=20000){
  let n=0;const passed=new Set(),handled=new Set();
  const r=VM.execute(fns,args,{trip:()=>++n>trips,visit:(e,fn)=>fn===f&&passed.add(e.site),handled:(e,fn)=>fn===f&&handled.add(e.handled),writeLine:()=>{},writeInt:()=>true});
  if(r.ok)return {passed,handled,ends:true,value:Array.isArray(r.value)?r.value.join(', '):String(r.value)};
  if(r.stuck)return {passed,handled,stops:true,code:r.code,line:r.line,site:r.site};
  if(['FuelExhausted','HostLimit'].includes(r.code))return {passed,unknown:true};
  return ['Invalid','Arity','TypeMismatch','Internal'].includes(r.code)?{passed,invalid:true,code:r.code,message:r.message}:{passed,handled,ends:true,value:error(r.code)};
 }
 const pure=!fns.some(x=>x.externalIO);
 const seat=x=>{const s=f.sites[x];return {line:s.line,kind:s.k,text:text(s,lines)}};
 if(options.args){
  const args=options.args.map((x,i)=>f.params[i]?.type==='int'?BigInt(x):Array.isArray(x)?x.map(BigInt):x);
  if(args.length!==f.params.length)return {ok:false,code:'Arity',line:f.line,message:'Supply exactly '+f.params.length+' inputs.'};
  if(!pure)return {ok:false,code:'Unsupported',line:f.line,message:'This program reads or writes, so its inputs do not settle a run.'};
  const r=run(args,options.trips??200000),out={...head,input:call(args),unsafe:[],safe:[],unknown:[]};
  if(r.invalid)return {ok:false,code:r.code,line:f.line,message:r.code==='Invalid'?'The program does not admit this input.':r.message};
  if(r.stops){const s=seat(r.site);return {...out,verdict:'unsafe',exact:true,error:error(r.code),at:s,why:[s.kind==='divide'?'The divisor in '+s.text+' on line '+s.line+' is zero.':s.kind==='index'?'The index in '+s.text+' on line '+s.line+' is outside the array.':'It'+does[s.kind]+s.text+' on line '+s.line+'.']}}
  if(r.ends)return {...out,verdict:'safe',exact:true,value:r.value,why:['It returned '+r.value+'.']};
  const h=open.length?Halt.decide(source,{entry,fault:{open},args}):{ok:true,verdict:'never',why:[none]};
  return h.ok&&h.verdict!=='unknown'?{...out,verdict:verdicts[h.verdict],exact:true,why:reason(h.why,verdicts[h.verdict])}:{...out,verdict:'unknown',exact:false,why:['It was still running when the machine stopped it, and no proof was found either way.']};
 }
 /* With one input, runs show where the answer changes. Bisect to the exact border and
    let the machine try to prove it. A number like 1021 need not stand in the program. */
 const near=[];
 if(pure&&open.length&&f.params.length===1&&f.params[0].type==='int'){
  const p=f.params[0],lo=p.domain?.[0]??p.floor,hi=p.domain?.[1]??p.ceiling,at=new Set([0n,1n,2n,3n,5n,10n,100n,1000n,3000n,-1n,-2n,-3n,-10n,-100n]);
  (function each(x){if(Array.isArray(x))x.forEach(each);else if(x&&typeof x==='object'){if(x.k==='num')for(const d of [-1n,0n,1n])at.add(x.v+d);if(x.exact)at.add(BigInt(x.exact));for(const y of Object.values(x))if(y&&typeof y==='object')each(y)}})(f.body);
  let left=60;const look=n=>{left--;const r=run([n],4000);return r.stops?'bad':r.ends?'good':null};
  const xs=[...at].filter(x=>(lo===undefined||x>=lo)&&(hi===undefined||x<=hi)&&x<10000n&&x>-10000n).sort((a,b)=>a<b?-1:1).slice(0,30).map(x=>[x,look(x)]).filter(x=>x[1]);
  for(let i=1;i<xs.length&&near.length<4&&left>0;i++)if(xs[i][1]!==xs[i-1][1]){
   let [a,was]=xs[i-1],b=xs[i][0];
   while(b-a>1n&&left>0){const m=(a+b)/2n-((a+b)%2n<0n?1n:0n),r=look(m);if(!r)break;if(r===was)a=m;else b=m}
   if(b-a===1n&&!at.has(a)&&!at.has(b))near.push(String(a));
  }
 }
 let machine=null;
 const ask=goal=>{
  const h=Halt.decide(source,{entry,brief:true,fault:{open,...(near.length?{near}:{}),...goal},see:m=>machine??=m});
  if(h.none)return h;
  if(!h.ok)return {verdict:'unknown',exact:false,unsafe:[],safe:[],unknown:['anything'],refused:h.message};
  const part=(xs,verdict)=>xs.map(({value,trips,...x})=>({...x,why:x.runs===true?['A run showed it.']:reason(x.why,verdict)}));
  return {verdict:verdicts[h.verdict],exact:h.exact,unsafe:part(h.halts,'unsafe'),safe:part(h.never,'safe'),mixed:h.mixed?.length?h.mixed:undefined,unknown:h.unknown};
 };
 // A proof must agree with a run of the real program.
 function agree(r,site,pass,own){
  if(pure)for(const [kind,xs] of [['unsafe',r.unsafe],['safe',r.safe]])for(const x of xs)if(x.args){
   const got=run(x.args),hit=own!==undefined?!!got.handled?.has(own):pass?got.passed.has(site):got.stops&&(site===undefined||got.site===site);
   if(kind==='unsafe'?(got.ends||got.stops)&&!hit:hit)throw Error('The proof and the run disagree on '+x.example);
   if(kind==='unsafe'&&!pass&&own===undefined&&got.stops){x.error=error(got.code);x.at=seat(got.site)}else if(got.ends)x.value=got.value;
  }
  return r;
 }
 const always={when:'always',cell:[],why:[f.handled.length?'Every operation is proved safe or handled.':'The ordinary checks prove every division and index'+(f.sites.some(s=>newer.has(s.k))?', and that every value fits':'')+'.']};
 const whole=open.length?ask({}):{verdict:'safe',exact:true,unsafe:[],safe:[always],unknown:[]};
 if(whole.none)return {ok:true,none:true};
 if(open.length)agree(whole);
 // Small inputs can show what no proof settled.
 const seen={unsafe:[],safe:[]},spots=new Map(open.map(n=>[n,{unsafe:null,safe:null}]));
 const real=xs=>xs.some(x=>!x.bare&&x.example);
 if(machine&&pure&&(!brief||!whole.exact&&!real(whole.unsafe))){
  let left=200000;
  for(const a of machine.samples.slice(0,brief?300:1500)){
   if(left<=0)break;const r=run(a,2000);left-=1+(r.unknown?2000:20);
   if(r.stops){if(seen.unsafe.length<3)seen.unsafe.push({example:call(a),args:a,error:error(r.code),at:seat(r.site)});const s=spots.get(r.site);if(s)s.unsafe??=call(a)}
   else if(r.ends&&seen.safe.length<3)seen.safe.push({example:call(a),args:a,value:r.value});
   for(const n of r.passed)if(!(r.stops&&r.site===n)){const s=spots.get(n);if(s)s.safe??=call(a)}
  }
 }
 if(whole.verdict==='unknown'&&seen.unsafe.length&&seen.safe.length)whole.verdict='depends';
 if(!real(whole.unsafe)&&!whole.exact&&seen.unsafe.length)whole.unsafe.push({when:seen.unsafe.map(x=>x.example).join(', '),why:['A run showed it.'],runs:true,...seen.unsafe[0]});
 const out={...head,...whole,seen,open:open.length};
 if(brief)return out;
 // Writing out an array is no index of its own.
 out.fitting=f.sites.filter(s=>newer.has(s.k)&&!open.includes(s.n)).length;
 out.sites=f.sites.filter(s=>!(newer.has(s.k)&&!open.includes(s.n))&&!s.e.quiet&&!(s.k==='index'&&s.e.index?.k==='num'&&!(lines[s.line-1]||'').includes(s.e.name+'['))).map(s=>{
  const base={n:s.n,line:s.line,kind:s.k,text:text(s,lines),...(s.limit!==undefined?{limit:String(s.limit)}:{}),...(s.write||s.e.grid?{alone:true}:{})};
  if(!open.includes(s.n))return {...base,verdict:'safe',exact:true,unsafe:[],safe:[{when:'always',why:['The ordinary checks prove it.']}]};
  const bad=open.length===1?whole:agree(ask({site:s.n}),s.n),spot=spots.get(s.n);
  if(bad.verdict==='safe'&&bad.exact)return {...base,...bad};
  const good=agree(ask({site:s.n,pass:true}),s.n,true);
  const some=real(bad.unsafe)||spot.unsafe,fine=real(good.unsafe)||spot.safe;
  // It never passes, so whenever a run comes here, it is bad.
  const verdict=good.verdict==='safe'&&good.exact&&some?'unsafe':some&&fine?'depends':'unknown';
  return {...base,verdict,exact:bad.exact,unsafe:bad.unsafe,safe:bad.safe,unknown:bad.unknown,example:spot.unsafe||undefined,fine:spot.safe||undefined};
 });
 // An operation that the source handles: which inputs need that?
 // Where no proof settles that, the ends of the types often show one input that does.
 let ends=null;
 const shown=n=>{
  if(!pure)return;
  if(!ends){
   let xs=[[]];for(const p of f.params){const hi=BigInt(p.domain?.[1]??p.ceiling??1000n),lo=BigInt(p.domain?.[0]??p.floor??-1000n),at=[...new Set([hi,lo,hi/1000n,1n,0n])].filter(v=>v>=lo&&v<=hi);if(xs.length*at.length<=700)xs=xs.flatMap(x=>at.map(v=>[...x,v]));else xs=xs.map(x=>[...x,at[0]])}
   ends=[...(machine?.samples||[]).slice(0,200),...xs].map(a=>[a,run(a,2000).handled]);
  }
  const a=ends.find(([,h])=>h?.has(n))?.[0];return a&&call(a);
 };
 out.handled=f.handled.filter(s=>!f.needless?.has(s.n)).map(s=>{
  const r=s.calm?{verdict:'safe',exact:true,unsafe:[]}:agree(ask({handled:s.n}),undefined,false,s.n),own=edges[s.how];
  return {line:s.line,kind:s.k,text:text(s,lines),how:s.how,...(own?{tag:own[r.verdict==='safe'&&r.exact?0:r.verdict==='unsafe'&&r.exact?1:2]}:{error:error(codes[s.k])}),verdict:r.verdict,exact:r.exact,unsafe:r.unsafe,...(r.exact||real(r.unsafe)?{}:{shown:shown(s.n)})};
 }).sort((a,b)=>a.line-b.line);
 // One run of the real program: where does this input stop?
 out.side=args=>{const r=run(args);return r.invalid?null:{verdict:r.stops?'unsafe':r.ends?'safe':'unknown',...(r.stops?{error:error(r.code),at:seat(r.site)}:{value:r.value})}};
 out.inputs=f.params.map((p,i)=>({name:p.name,type:p.type,low:p.floor??p.domain?.[0],high:p.ceiling??p.domain?.[1]}));
 if(!(whole.verdict==='safe'&&whole.exact)){
  if(whole.verdict==='depends')out.repair=repaired(source,f,whole,entry);
  out.repairs=[typed(source,f,out.repair,entry),out.repair,returned(source,f,out.sites,entry),limited(source,out.sites,entry)].filter(Boolean);
  // A write and a grid have no Result, so match cannot handle them.
  out.inside=out.sites.some(s=>s.verdict!=='safe'&&s.alone)?'if':'if or match';
 }
 return out;
}
/* The same function with safe inputs as a requirement. Its callers then have to
   prove it. First rule out each unsafe region, then try one safe region. The
   compiler must accept the function, or no repair is offered. */
const contrary={'==':'!=','!=':'==','<=':'>','>':'<=','>=':'<','<':'>='};
function outside(when){   // the comparisons that say: not in this region
 const list=/^(\w+) is (-?\d+(?:, -?\d+)*)$/.exec(when);if(list)return list[2].split(', ').map(v=>list[1]+' != '+v);
 const m=/^([^=<>!]+) (==|!=|<=|>=|<|>) ([^=<>!]+)$/.exec(when);
 if(!m||/ and | is /.test(when))return null;
 const [,a,op,b]=m;
 if(/^-?\d+$/.test(b)&&/^[<>]=$/.test(op))return [op==='<='?a+' >= '+(BigInt(b)+1n):a+' <= '+(BigInt(b)-1n)];
 return a.startsWith('len(')&&op==='<='?[b+' < '+a]:[a+' '+contrary[op]+' '+b];
}
const inside=when=>when.split(' and ').flatMap(c=>{const m=/^(-?\d+) <= (.+) <= (-?\d+)$/.exec(c);return m?[m[2]+' >= '+m[1],m[2]+' <= '+m[3]]:[c]});
function repaired(source,f,r,entry){
 const known=xs=>merge(xs.filter(x=>x.cell&&!x.bare&&!x.runs)).map(x=>x.when),not=known(r.unsafe).map(outside),parts=known(r.safe);
 const tries=[...(r.exact&&not.length&&!not.includes(null)?[{conds:[...new Set(not.flat())],all:true}]:[]),...parts.map(p=>({conds:inside(p),all:r.exact&&parts.length===1}))];
 for(const {conds,all} of tries){
  const src=source.replace(/\r\n/g,'\n').split('\n');let put=f.line;while(/^\s*require\b/.test(src[put]||''))put++;
  src.splice(put,0,...conds.map(c=>'    require '+c));
  const text=src.join('\n');if(!compiles(text,entry))continue;
  return {how:'require',lines:conds.map(c=>'require '+c),source:text,all};
 }
}
const compiles=(text,entry)=>{try{R.compile(text,{optimize:false,entry});return true}catch(e){if(!e?.diagnostic)throw e;return false}};
/* The same promise in the types: nonzero int, or a range. */
function typed(source,f,repair,entry){
 if(!repair)return;
 const lines=source.replace(/\r\n/g,'\n').split('\n'),by=new Map();
 for(const l of repair.lines){const m=/^require (\w+) (!=|>=|<=) (-?\d+)$/.exec(l);if(!m)return;by.set(m[1],{...by.get(m[1]),[m[2]]:m[3]})}
 const say=[];
 for(const [name,c] of by){
  const type=c['!=']==='0'&&Object.keys(c).length===1?'nonzero int':c['>=']!==undefined&&c['<=']!==undefined&&c['!=']===undefined?'int['+c['>=']+'..'+c['<=']+']':null;
  const old=new RegExp('([(,]\\s*'+name+'\\s*:\\s*)int(?=\\s*[,)])');if(!type||!old.test(lines[f.line-1]))return;
  lines[f.line-1]=lines[f.line-1].replace(old,'$1'+type);say.push(name+': '+type);
 }
 const text=lines.join('\n');return compiles(text,entry)?{how:'type',lines:say,source:text,all:repair.all}:undefined;
}
/* The line stores or returns the value of e, and nothing else: its two parts. Null if
   not, and undefined if the line was changed before. */
function stored(l,s){
 const e=s.text.replace(/ into [^()]*$/,''),m=/^(\s*(?:return |(?:(?:let|var) )?\w+(?:\s*:[^=]*(?:\[[^\]]*\])?)? = ))(.*?)\s*$/.exec(l);if(!m)return null;
 return m[2]===e?{head:m[1],e}:m[2]==='('+e+')?'?undefined:null;
}
/* The same function, with the nearest value that fits. */
function limited(source,sites,entry){
 const lines=source.replace(/\r\n/g,'\n').split('\n'),bad=new Map();
 for(const s of sites)if(s.verdict!=='safe'){if(s.kind!=='over'&&s.kind!=='under')return;bad.set(s.line,[...bad.get(s.line)||[],s])}
 const said=[];
 for(const [line,xs] of bad){
  const w=stored(lines[line-1],xs[0]);if(!w||xs.length>2||xs.some(x=>x.text!==xs[0].text))return;
  let e=w.e;for(const x of xs)e=(x.kind==='over'?'min(':'max(')+e+', '+(x.limit<0?'0 - '+x.limit.slice(1):x.limit)+')';
  lines[line-1]=w.head+e;said.push((w.head+e).trim());
 }
 const text=lines.join('\n');return said.length&&compiles(text,entry)?{how:'limit',lines:said,source:text,all:true}:undefined;
}
/* The same function, handing the error to its caller as a Result. */
function returned(source,f,sites,entry){
 const lines=source.replace(/\r\n/g,'\n').split('\n'),at=f.line-1,head=lines[at].replace(/->\s*((?:nonzero\s+)?int(?:\s*(?:\[[^\]=]*\]|\{[^}=]*\}))?|[iu]\d+|text)(?=\s*(?::|when\b))/,'-> Result[$1]');
 const already=/->\s*Result\[/.test(lines[at]);if(head===lines[at]&&!already)return;lines[at]=head;
 for(const s of sites.filter(s=>s.verdict!=='safe').sort((a,b)=>b.text.length-a.text.length)){
  if(s.kind==='over'||s.kind==='under'){
   const w=stored(lines[s.line-1],s);if(w===null)return;
   if(w&&w.head.trim()!=='return')lines[s.line-1]=w.head+'('+w.e+')?';continue;
  }
  if(!['divide','index','empty'].includes(s.kind))return;
  const l=lines[s.line-1],i=l.indexOf(s.text);if(i<0||l.indexOf(s.text,i+1)>=0)return;
  if(l.trim()==='return '+s.text)continue;
  lines[s.line-1]=l.slice(0,i)+(s.kind==='divide'?'('+s.text+')?':s.text+'?')+l.slice(i+s.text.length);
 }
 // A call to itself now returns a Result as well.
 for(let k=f.line;k<lines.length&&!/^\S/.test(lines[k]);k++)for(let i=0;;){
  const m=new RegExp('\\b'+f.name+'\\(').exec(lines[k].slice(i));if(!m)break;
  let j=i+m.index+m[0].length,depth=1;for(;depth&&j<lines[k].length;j++)depth+=lines[k][j]==='('?1:lines[k][j]===')'?-1:0;
  const whole=/^\s*return $/.test(lines[k].slice(0,i+m.index))&&!lines[k].slice(j).trim();
  if(!whole)lines[k]=lines[k].slice(0,j)+'?'+lines[k].slice(j);i=i+m.index+m[0].length;
 }
 const text=lines.join('\n'),type=/-> (Result\[.*?\](?:\])?)(?=\s*(?::|when\b))/.exec(head);
 return compiles(text,entry)?{how:'result',lines:[already?'? after the operation':'-> '+type[1]],source:text,all:true}:undefined;
}
/* The whole program. A function may rely on the ones that it calls, so the first
   unsafe one is the one to repair, and its callers wait. */
function program(source){
 try{source=R.ranged(source)}catch(e){if(!e?.diagnostic)throw e;return {ok:false,code:e.code,line:e.line,message:e.message}}
 const accepted=R.check(source),main=accepted.ok?undefined:first(source);
 const r=decide(source,main===undefined?{}:{entry:main});if(!r.ok)return r;
 return {...r,accepted:accepted.ok,refused:accepted.ok?undefined:accepted.message,...(accepted.ok?{helpers:others(source).map(([entry,asks])=>({...decide(source,{entry}),asks}))}:{})};
}
const others=source=>R.compile(source,{optimize:false}).slice(0,-1).filter(f=>f.sites.some(s=>!newer.has(s.k)||f.hazards.has(s.n))||f.handled.length).map(f=>[f.name,!!f.pacts?.some(j=>j.pre)]);
function first(source){
 // Every function before the last, in the order in which they are checked.
 const names=[...source.matchAll(/^(?:\w+ +)?def +(\w+)/gm)].map(m=>m[1]);
 for(const name of names.slice(0,-1)){let r;try{r=decide(source,{entry:name,brief:true})}catch{continue}if(r.ok&&!(r.verdict==='safe'&&r.exact)){try{R.compile(source,{optimize:false,entry:name})}catch(e){if(['DivideByZero','OutOfBounds','Range','Nonzero','Empty','Capacity'].includes(e?.code))return name}}}
}
const titles={unsafe:'NEVER SAFE',safe:'SAFE',depends:'SAFE FOR SOME INPUTS',unknown:'UNKNOWN'};
function report(r){
 const out=[],put=(...x)=>out.push(...x);
 if(r.input){put((r.verdict==='unsafe'?'UNSAFE':titles[r.verdict])+' · '+r.input,...r.why.map(w=>'  '+w));return out.join('\n')}
 const part=(title,xs)=>{for(const x of xs){
  put(title+(x.when==='always'?'for every admitted input':'when '+x.when)+(x.runs===true?'   (shown by running)':''),...(x.why||[]).map(w=>'  '+w));
  if(x.example&&!x.bare)put('  Example: '+x.example+(x.error?does[x.at.kind]+x.at.text+' on line '+x.at.line+'.':x.value!==undefined?' returns '+x.value+'.':'.'));
 }};
 const one=r=>{
  put((r.verdict==='safe'&&!r.exact?titles.unknown:titles[r.verdict])+' · '+r.name+(r.exact||r.verdict==='unknown'?'':', though not every input was decided'));
  if(r.asks)put('  This is about '+r.name+' when it runs by itself. Every call in this program is proved to leave it enough room.');
  for(const s of r.sites){
   put('','  '+words[s.kind][s.verdict]+' · line '+s.line+' · '+s.text);
   if(s.verdict==='safe'){for(const w of s.safe[0]?.why||[])put('    '+w);continue}
   if(s.verdict==='unsafe'){put('    In every run that gets here.'+(s.example?' Example: '+s.example+'.':''));continue}
   if(r.sites.filter(x=>x.verdict!=='safe').length>1){for(const x of s.unsafe)put('    '+being[s.kind]+(x.when==='always'?'for every input':'when '+x.when)+(x.example?', for example in '+x.example:'')+'.')}
   else if(s.example)put('    '+being[s.kind]+'in '+s.example+(s.fine?', and not in '+s.fine+'.':', after it was fine here before.'));
  }
  for(const s of r.handled||[]){
   put('','  '+(s.tag||'HANDLED')+' · line '+s.line+' · '+s.text);
   const xs=merge(s.unsafe),who=edges[s.how]?edges[s.how][4]:s.how==='caller'?'The caller gets '+s.error+' as a Result':'The program handles '+s.error+' itself';
   put('    '+(s.verdict==='safe'&&s.exact?edges[s.how]?edges[s.how][3]:'It is never needed. '+({divide:'The divisor is not zero.',index:'The index is inside.'}[s.kind]||'The value always fits.'):who+(xs.length&&s.exact&&!xs.some(x=>x.runs)?' '+xs.map(x=>x.when==='always'?'for every input that gets here':'when '+x.when).join(', or ')+(xs[0].example&&!xs[0].bare?', for example for '+xs[0].example:''):s.shown?' for some inputs, for example for '+s.shown:' if the result does not fit')+'.'));
  }
  put('');part('Unsafe ',merge(r.unsafe));if(r.unsafe.length&&r.safe.length)put('');part('Safe ',merge(r.safe));
  if(!r.exact&&r.unknown?.length)put('','Not decided: '+(r.unknown.length>4?['the other inputs']:r.unknown).map(u=>u==='always'?'every other input':u).join('; ')+'.');
 };
 one(r);
 if(r.accepted===false){
  if(r.verdict==='safe'&&r.exact)put('','The compiler refuses this program for another reason: '+r.refused);
  else{
   put('','Refused. The compiler accepts '+r.name+' only when every '+(r.sites.some(s=>!['divide','index'].includes(s.kind))?'operation':'division and index')+' is proved safe or handled.','It accepts each of these:');
   for(const x of r.repairs)put('  '+x.lines.join(x.how==='type'?', ':' and ')+(x.how==='limit'?'   The nearest value that fits.':x.how==='result'?'   The caller handles the error.':'   Every caller proves it.'+(x.all?'':' This leaves out some safe inputs.')));
   put('  '+r.inside+' in the function   It handles the bad value itself.');
  }
 }
 for(const h of r.helpers||[]){put('','');if(h.ok)one(h);else put(h.message)}
 return out.join('\n');
}
return {decide,program,report,words,does,merge};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Safety;
