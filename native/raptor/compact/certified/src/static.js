'use strict';
// Optional allocation-free backend. Source integers retain their mathematical
// meaning. Export only a finite ABI whose admitted values and all evaluated
// subexpressions have independently verified signed 64-bit representations.
const R = require('./engine.js');
const MIN = -(1n << 63n), MAX = (1n << 63n) - 1n;
const lesser = (x,y) => x < y ? x : y;
const greater = (x,y) => x > y ? x : y;
const abs = x => x < 0n ? -x : x;
const has = (a,v) => a.lo <= v && v <= a.hi && !(a.nz && v === 0n);
const refuse = (s, code, message) => { throw {ok:false,code,line:s?.line || 1,message}; };
const unsupported = (s, what) => refuse(s,'StaticSubset',what+' is outside the allocation-free subset.');
function span(lo, hi=lo, nz=false) {
  if (nz && lo === 0n) lo++;
  if (nz && hi === 0n) hi--;
  if (lo > hi) return null;
  return {lo,hi,nz:nz || lo > 0n || hi < 0n};
}
function checked(s,a) {
  if (!a || a.lo < MIN || a.hi > MAX)
    refuse(s,'StaticRange','A reachable intermediate may exceed the signed machine range. Use the exact backend or strengthen the input contract.');
  return a;
}
const join = (a,b) => !a ? b : !b ? a :
  span(lesser(a.lo,b.lo), greater(a.hi,b.hi), a.nz && b.nz);
function range(xs) { return span(xs.reduce(lesser), xs.reduce(greater)); }
function info(a) {
  const bits = n => n === 0n ? 0 : n.toString(2).length;
  const signed = a.lo < 0n;
  const n = signed ? 1+Math.max(bits(~a.lo),bits(greater(0n,a.hi))) : Math.max(1,bits(a.hi));
  const width = [8,16,32,64].find(w => w >= n);
  return {lo:String(a.lo),hi:String(a.hi),nonzero:a.nz,bits:n,cell:(signed?'':'u')+'int'+width+'_t'};
}
function bound(x,s) {
  if (typeof x === 'bigint' || Number.isSafeInteger(x) || (typeof x === 'string' && /^[+-]?\d+$/.test(x)))
    return BigInt(x);
  refuse(s,'StaticContract','Use integer bounds or exact decimal strings.');
}
function literal(n) {
  if (n === MIN) return 'INT64_MIN';
  const text = 'INT64_C('+abs(n)+')';
  return n < 0n ? '(-'+text+')' : text;
}
function checkContract(s,a,line) {
  if ((s.domain && (a.lo < s.domain[0] || a.hi > s.domain[1])) ||
      (s.floor !== undefined && a.lo < s.floor) || (s.ceiling !== undefined && a.hi > s.ceiling) ||
      (s.nonzero && !a.nz)) refuse(line,'StaticContract','Cannot certify the declared contract.');
}
const flip = {'==':'==','!=':'!=','<':'>','>':'<','<=':'>=','>=':'<='};
const inverse = {'==':'!=','!=':'==','<':'>=','>':'<=','<=':'>','>=':'<'};
function arithmetic(s,a,b,same,op) {
  const [l,h,x,y] = [a.lo,a.hi,b.lo,b.hi];
  switch(op) {
    case '+': return span(l+x,h+y);
    case '-': return same ? span(0n) : span(l-y,h-x);
    case '*': {
      if (same) return span(greater(l,0n)**2n+lesser(h,0n)**2n,greater(l*l,h*h),a.nz);
      const p = range([l*x,l*y,h*x,h*y]);
      return span(p.lo,p.hi,a.nz && b.nz);
    }
    case '/': case '%': {
      if (!b.nz) refuse(s,'StaticDivisor','A nonzero divisor was not established.');
      if (has(a,MIN) && has(b,-1n)) refuse(s,'StaticRange','Signed division or remainder could evaluate the machine minimum with −1.');
      if (op === '%') {
        const m = greater(abs(x),abs(y))-1n;
        return span(greater(-m,lesser(0n,l)),lesser(m,greater(0n,h)));
      }
      // Truncation is monotone on each side of the excluded zero.
      const ds = [x,y,...[-1n,1n].filter(d=>has(b,d))];
      return range(ds.flatMap(d=>[l/d,h/d]));
    }
    case 'min': return span(lesser(l,x),lesser(h,y),a.nz && b.nz);
    case 'max': return span(greater(l,x),greater(h,y),a.nz && b.nz);
    case '>': case '>=': case '<': case '<=': case '!=': case '==': return span(0n,1n);
    default: unsupported(s,op);
  }
}
function emitStatic(source, name='raptor_static', options={}) {
  try {
    if (typeof name !== 'string' || !/^raptor_[a-zA-Z][a-zA-Z0-9_]{0,36}$/.test(name))
      refuse(null,'ExportName','Use a short name beginning with raptor_.');
    const fns = R.compile(source, {machine:false}), f = fns.at(-1);
    if (fns.length !== 1 || f.mode !== 'finite' || f.unit || f.maybe || f.type !== 'int')
      refuse(f,'StaticSubset','Expected a single function that is proved to halt and returns a plain integer.');
    if (f.requires.length) unsupported(f,'A requirement between inputs');
    const bounds = options.bounds ?? {};
    for (const key of Object.keys(bounds))
      if (!f.params.some(p=>p.name===key)) refuse(f,'StaticContract','Unknown profile input '+key+'.');
    const profile = new Map(), declarations = new Map(), facts = new Map(), loops = new Map();
    const saved = new Map(), initial = new Map();
    let result,work=0,serial=0,ops=0;
    const fresh = ()=>'v'+serial++;
    const spend = s => { if (++work > 200000) refuse(s,'StaticBudget','Static analysis exceeded its work budget.'); };
    function record(s,a) { checked(s,a); facts.set(s,join(facts.get(s),a)); return a; }
    function bind(env,s,a,id) {
      if (!declarations.has(s)) declarations.set(s,id ?? fresh());
      checkContract(s,a,s);
      saved.set(s,join(saved.get(s),a));
      env.set(s.name,{s,a});
    }
    f.params.forEach((p,i)=>{
      const n = p.exact;
      if (n > 1024) unsupported(f,'An array longer than 1024 elements');
      if (!(p.type==='int' || (n && /^int\[\d+\]$/.test(p.type)))) unsupported(f,'Variable-length or text input');
      const spec = Object.prototype.hasOwnProperty.call(bounds,p.name) ? bounds[p.name] : undefined;
      const {domain, floor, ceiling} = p;
      let lo = (domain||p.cells?.domain)?.[0], hi=(domain||p.cells?.domain)?.[1];
      if (floor !== undefined) lo = lo===undefined ? floor : greater(lo,floor);
      if (ceiling !== undefined) hi = hi===undefined ? ceiling : lesser(hi,ceiling);
      if (spec !== undefined) {
        if (!Array.isArray(spec)||spec.length!==2) refuse(f,'StaticContract','Expected [low, high] for '+p.name+'.');
        const a=bound(spec[0],f), b=bound(spec[1],f);
        lo=lo===undefined?a:greater(lo,a); hi=hi===undefined?b:lesser(hi,b);
      }
      if (lo===undefined || hi===undefined)
        refuse(f,'StaticUnbounded','No finite input range for '+p.name+'. Supply explicit profile bounds or use exact arithmetic.');
      const a=span(lo,hi,!!p.nonzero);
      if(!a)refuse(f,'StaticContract','Empty range for '+p.name+'.');
      checked(f,a);
      profile.set(p,a);
      bind(initial,p,a,'p'+i);
    });
    const collection=(env,s,n)=>{
      const p=env.get(n)?.s;
      if(!p?.exact)unsupported(s,'Non-array value');
      return p;
    };
    function expr(s,env) {
      spend(s);
      const next = e=>expr(e,env);
      switch(s.k){
        case 'num': return record(s,span(s.v));
        case 'name': {
          const b = env.get(s.name);
          if (!b || b.s.exact) unsupported(s,'Non-scalar operand');
          return record(s,b.a);
        }
        case 'index': {
          const p = collection(env,s,s.name), i = next(s.index);
          if (i.lo < 0n || i.hi >= BigInt(p.exact)) refuse(s,'StaticIndex','Array position is not proved in bounds.');
          return record(s,profile.get(p));
        }
        case 'logic': {
          ops++; next(s.a);
          expr(s.b,fork(env,s.a,s.op==='and')||env);
          return record(s,span(0n,1n));
        }
        case 'binary': {
          ops++;
          const same=s.a.k==='name' && s.b.k==='name' && s.a.name===s.b.name;
          return record(s,arithmetic(s,next(s.a),next(s.b),same,s.op));
        }
        case 'call':
          ops++;
          if (s.name==='len') return record(s,span(BigInt(collection(env,s,s.args[0].name).exact)));
          if (s.name==='min'||s.name==='max')
            return record(s,arithmetic(s,next(s.args[0]),next(s.args[1]),false,s.name));
          unsupported(s,s.name);
        default: unsupported(s,s.k);
      }
    }
    // A path is null iff no reachable execution can continue along it.
    function fork(env,e,yes) {
      // The joined facts in 'facts' may include earlier loop iterations.
      // Narrow using this iteration's scalar bindings and constant lengths.
      if (e.k==='logic') {
        const both=(e.op==='and')===yes, a=fork(env,e.a,yes), other=both?a:fork(env,e.a,!yes);
        const b=other&&fork(other,e.b,yes);
        return both?b:merge(env,a,b);
      }
      let path=new Map(env);
      function constrain(a,b,op) {
        if(a.k!=='name'||!path) return;
        const rhs=b.k==='name'?env.get(b.name).a:b.k==='num'?span(b.v):facts.get(b);
        const cell=env.get(a.name);
        if(!rhs||!cell)return;
        let {lo,hi,nz}=cell.a;
        switch(op){
          case '==':
            lo=greater(lo,rhs.lo); hi=lesser(hi,rhs.hi); nz=nz||rhs.nz; break;
          case '!=':
            if(rhs.lo===rhs.hi) {
              const n=rhs.lo;
              if(n===lo)lo++; if(n===hi)hi--; if(n===0n)nz=true;
            }
            break;
          case '<=': hi=lesser(hi,rhs.hi); break;
          case '<': hi=lesser(hi,rhs.hi-1n); break;
          case '>=': lo=greater(lo,rhs.lo); break;
          case '>': lo=greater(lo,rhs.lo+1n); break;
        }
        const v=span(lo,hi,nz);
        path=v?path.set(a.name,{s:cell.s,a:v}):null;
      }
      const op=yes?e.op:inverse[e.op];
      constrain(e.a,e.b,op);
      constrain(e.b,e.a,flip[op]);
      return path;
    }
    function merge(base,x,y) {
      if(!x&&!y)return null;
      return new Map([...base].map(([key,cell])=>[key,{s:cell.s,a:join(x?.get(key).a,y?.get(key).a)}]));
    }
    function analyze(body,start,inLoop=false) {
      if (!start) return null;
      let env = new Map(start);
      for (const s of body) {
        if (!env) break;
        spend(s);
        switch(s.k){
          case 'return': {
            if (inLoop) unsupported(s,'A return inside a loop');
            const a=expr(s.e,env); checkContract(f,a,s);
            result=join(result,a); env=null; break;
          }
          case 'var': case 'let': bind(env,s,expr(s.e,env));break;
          case 'set': {
            const x=env.get(s.name),a=expr(s.e,env);
            checkContract(x.s,a,s);
            saved.set(x.s,join(saved.get(x.s),a));
            env.set(s.name,{s:x.s,a}); break;
          }
          case 'if': {
            expr(s.e,env);
            // Check both sides. An unreachable side is checked conservatively
            // in its pre-branch environment, keeping the emitted C fully typed.
            const y=analyze(s.yes,fork(env,s.e,true)||env,inLoop);
            const n=analyze(s.no,fork(env,s.e,false)||env,inLoop);
            env=merge(env,y,n);break;
          }
          case 'for': {
            const p=s.from?collection(env,s,s.from):null, count=p?p.exact:s.count;
            if(count===0) unsupported(s,'An empty range');
            loops.set(s,count);
            if (!p) checked(s,span(s.start));
            for(let j=0;j<count;j++){
              const entry=new Map(env);
              bind(entry,s,p?profile.get(p):checked(s,span(s.start+BigInt(j))));
              const back=analyze(s.body,entry,true);
              env=merge(env,back,null);
            }
            break;
          }
          case 'while': {
            let head=env,exit=null,visits=0;
            for (;;) {
              expr(s.e,head);
              exit=merge(env,exit,fork(head,s.e,false));
              const body=fork(head,s.e,true);
              if(!body) break;
              if(++visits>10000)refuse(s,'StaticBudget','A finite iteration bound could not be certified within 10000 steps.');
              head=merge(env,analyze(s.body,body,true),null);
            }
            loops.set(s,Math.max(visits,loops.get(s)||0));
            env=exit;
            break;
          }
          default: unsupported(s,s.k);
        }
      }
      return env;
    }
    if(analyze(f.body,initial) || !result)refuse(f,'StaticReturn','Every execution needs an integer result.');
    const lines=['/* Generated C11. Inputs are checked before any user arithmetic. */',
      '#include <stdint.h>','#include <stdbool.h>',
      'typedef struct { bool ok; union { int64_t value; unsigned invalid_arg; }; } '+name+'_result;'];
    let depth=0;
    const line=s=>lines.push('    '.repeat(depth)+s);
    const open=s=>{line(s+' {');depth++;};
    const close=()=>{depth--;line('}');};
    const args=f.params.map((p,i)=>{
      let t='int64_t';
      if(p.exact){
        t=name+'_arg'+i;
        line('typedef struct { int64_t items['+p.exact+']; } '+t+';');
      }
      return t+' p'+i;
    });
    const calls=new Set([...facts.keys()].filter(e=>e.k==='call' && e.name!=='len').map(e=>e.name));
    for(const m of calls)
      line('static inline int64_t '+name+'_'+m+'(int64_t x, int64_t y) { return x '+(m==='min'?'<':'>')+' y ? x : y; }');
    open(name+'_result '+name+'('+(args.join(', ')||'void')+')');
    const vars=new Map();
    f.params.forEach((p,i)=>{
      vars.set(p.name,'p'+i);
      line('(void)p'+i+';');
      const a=profile.get(p), tests=[],v='p'+i+(p.exact?'.items[j]':'');
      if(a.lo!==MIN)tests.push(v+' < '+literal(a.lo));
      if(a.hi!==MAX)tests.push(v+' > '+literal(a.hi));
      if(a.nz && a.lo<0n && a.hi>0n)tests.push(v+' == 0');
      if(tests.length){
        if(p.exact)open('for (uint32_t j=0; j<'+p.exact+'; ++j)');
        line('if ('+tests.join(' || ')+') return ('+name+'_result){.ok=false,.invalid_arg='+ (i+1) +'};');
        if(p.exact)close();
      }
    });
    const wide=x=>'((int64_t)('+x+'))';
    function code(e,env){
      const sub=x=>code(x,env);
      switch(e.k){
        case 'num':return literal(e.v);
        case 'name':return wide(env.get(e.name));
        case 'index':return env.get(e.name)+'.items['+sub(e.index)+']';
        case 'logic':return '('+sub(e.a)+(e.op==='and'?' && ':' || ')+sub(e.b)+')';
        case 'binary':return '('+sub(e.a)+' '+e.op+' '+sub(e.b)+')';
        case 'call':
          if(e.name==='len')return literal(facts.get(e).lo);
          return name+'_'+e.name+'('+e.args.map(sub).join(', ')+')';
        default:unsupported(e,e.k);
      }
    }
    function declare(s,env,rhs){
      const id=declarations.get(s),t=info(saved.get(s)).cell;
      line(t+' '+id+' = ('+t+')('+rhs+');');
      line('(void)'+id+';');
      env.set(s.name,id);
    }
    function emit(body,outer) {
      const env=new Map(outer);
      for(const s of body) {
        switch(s.k){
          case 'return':line('return ('+name+'_result){.ok=true,.value='+code(s.e,env)+'};');break;
          case 'var': case 'let': declare(s,env,code(s.e,env));break;
          case 'set':line(env.get(s.name)+' = '+code(s.e,env)+';');break;
          case 'if':
            open('if ('+code(s.e,env)+')');emit(s.yes,env);close();
            if(s.no.length){open('else');emit(s.no,env);close();}
            break;
          case 'for': {
            const counter=fresh(),inner=new Map(env);
            open('for (uint32_t '+counter+'=0; '+counter+'<'+loops.get(s)+'; ++'+counter+')');
            declare(s,inner,s.from?env.get(s.from)+'.items['+counter+']':literal(s.start)+' + '+wide(counter));
            emit(s.body,inner);close();break;
          }
          case 'while':
            if(loops.get(s)){open('while ('+code(s.e,env)+')');emit(s.body,env);close();}
            break;
          default:unsupported(s,s.k);
        }
      }
    }
    emit(f.body,vars);
    close();
    const report={
      name, abi:'C11', heapBytes:0, maxSourceBinaryAndBuiltinEvaluations:ops, inputChecks:'once at entry', arithmetic:'signed 64-bit, ranges checked before emission',
      parameters:[...profile].map(([p,a])=>({name:p.name,length:p.exact||1,...info(a),abiCell:'int64_t'})),
      locals:[...saved].filter(([p])=>!profile.has(p)).map(([p,a])=>({name:p.name,line:p.line,...info(a)})),
      output:info(result),iterations:[...loops].map(([s,max])=>({line:s.line,max})),analysisWork:work,
      evidence:[...facts].filter(([s])=>['binary','index','call'].includes(s.k)).map(([s,a])=>({line:s.line,op:s.op||s.k,...info(a)}))
    };
    return {ok:true,code:lines.join('\n')+'\n',report};
  } catch(e) {
    if(e?.ok===false) return {ok:false,code:e.code,line:e.line,message:e.message};
    throw e;
  }
}
module.exports=emitStatic;
