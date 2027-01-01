'use strict';
// A freestanding CLI for a checked finite_int island in an exact-integer
// program. No change to the callable ABI. Only emit after interval execution
// of the entire argument box, including the zero-trip exits of ranged loops.
// An unknown bound, unsupported syntax or exhausted proof budget declines.
const decline=Symbol('not a proven finite CLI');
const need=ok=>{if(!ok)throw decline};
const MAX=(1n<<63n)-1n, EXACT=1n<<53n;
const plain=x=>!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&!x.nonzero;
const lo=(a,b)=>a<b?a:b, hi=(a,b)=>a>b?a:b;
const span=(a,b=a)=>{need(a>=-MAX&&a<=b&&b<=MAX);return [a,b]};
const unite=(a,b)=>span(lo(a[0],b[0]),hi(a[1],b[1]));
const exact=a=>{need(a[0]===a[1]);return a[0]};
const safe=a=>{need(a[0]>=-EXACT&&a[1]<=EXACT);return a.map(Number)};
const literal=n=>{span(n);return n<0n?'(-INT64_C('+(-n)+'))':'INT64_C('+n+')'};
function intOp(op,[a,b],[c,d]) {
  switch(op){
    case '+':return span(a+c,b+d);
    case '-':return span(a-d,b-c);
    case '*':return span(lo(lo(a*c,a*d),lo(b*c,b*d)),hi(hi(a*c,a*d),hi(b*c,b*d)));
    case '%':
      need(c===d&&c>0n);
      return a===b?span(a%c):span(a<0n?1n-c:0n,b>0n?c-1n:0n);
    default:throw decline;
  }
}

// An immutable, single-input dependency such as y = x*x + c can make
// uncorrelated floating bounds useless. Split x by magnitude and recompute
// the dependent interval on each piece. Cache only enlarged input boxes.
// IEEE operations under round-to-nearest are monotone in each operand on
// fixed signs. Include all four corners, rejecting a divisor spanning zero.
function fpBox(op,[a,b],[c,d]){
  if(op==='+')return [a+c,b+d];
  if(op==='-')return [a-d,b-c];
  need(op==='*'||op==='/'&&(c>0||d<0));
  const v=op==='*'?[a*c,a*d,b*c,b*d]:[a/c,a/d,b/c,b/d];
  return [Math.min(...v),Math.max(...v)];
}
function outputBound(vars,evalBox,uncertain){
  const all=[1n-EXACT,EXACT-1n],memo=new Map();
  const pair=vars.find(v=>v.dep&&vars.includes(v.dep));
  if(!pair||vars.length!==2){uncertain();return ()=>all}
  const x=pair.dep,y=pair;
  return ()=>{
    const [a,b]=x.r;
    const k=hi(-a,b).toString(2).length;
    if(memo.has(k))return memo.get(k);
    let result;
    function include(piece){
      const t=new Map([[x,piece]]);
      t.set(y,y.form(t));
      const [l,h]=evalBox(t);
      need(Number.isFinite(l)&&Number.isFinite(h));
      const z=span(hi(1n-EXACT,BigInt(Math.floor(l))),lo(EXACT-1n,BigInt(Math.ceil(h))));
      result=result?unite(result,z):z;
    }
    try {
      include(span(0n));
      for(let v=1n;v<1n<<BigInt(k);v*=2n){
        include(span(v,2n*v-1n));
        include(span(1n-2n*v,-v));
      }
    } catch(e) {
      if(e!==decline)throw e;
      uncertain();result=all;
    }
    memo.set(k,result);
    return result;
  };
}

// Nonzero magnitude is between 2^min and 2^max. Addition can cancel,
// but two binary64 values have a common lattice of spacing >= 2^(min-52).
// Reject any expression whose intermediate results might under/overflow.
// Negative roots, zero divisors and invalid final conversions take the
// wildcard error arm, as required by the finite_int adapter.
function island(tree,env,emit,fresh,output,code,finish,parts){
  // In the binade [2^52,2^53] every binary64 is an integer. Subtracting
  // an integral bias here is exact. Only elide guards when every observed
  // input interval (including loop exits) also proves the FP operations
  // defined. No reassociation, reciprocal estimates or contraction.
  const add=tree.a,bias=tree.b;
  let canRemove=tree.k==='binary'&&tree.op==='-'&&add.k==='binary'&&add.op==='+'&&
    bias.k==='num'&&add.b.k==='num'&&bias.v===add.b.v&&bias.v>=1n<<52n&&bias.v<EXACT;
  let visited=false;
  const remove=[];
  const guard=text=>{remove.push(code.length);emit(text)};
  const vars=new Set();
  function value(expr,min,max,box){
    need(min>=-1022&&max<=1023);
    const name=fresh();
    emit('const double '+name+' = '+expr+';');
    return {name,min,max,box};
  }
  function walk(e){
    need(plain(e));
    if(e.k==='num'){
      const r=safe(span(e.v));
      return value('double('+literal(e.v)+')',0,53,()=>r);
    }
    if(e.k==='call'&&e.args.length===1){
      const arg=e.args[0];
      if(e.name==='real'){
        if(arg.k==='num')return walk(arg);
        const v=env.get(arg.name);
        need(arg.k==='name'&&plain(arg)&&v&&!v.array);
        vars.add(v);
        return value('double('+v.name+')',0,53,t=>safe(t.get(v)));
      }
      need(e.name==='sqrt');
      const a=walk(arg);
      guard('if ('+a.name+' < 0.0) return false;');
      return value('fp_root('+a.name+')',Math.floor(a.min/2),Math.ceil(a.max/2),
        t=>{const [l,h]=a.box(t);need(l>=0);return [Math.sqrt(l),Math.sqrt(h)]});
    }
    need(e.k==='binary'&&['+','-','*','/'].includes(e.op));
    const a=walk(e.a),b=walk(e.b),op=e.op;
    let min,max;
    if(op==='/'){
      guard('if ('+b.name+' == 0.0) return false;');
      min=a.min-b.max;max=a.max-b.min;
    } else if(op==='*'){
      min=a.min+b.min;max=a.max+b.max;
    } else {
      min=Math.min(a.min,b.min)-52;max=Math.max(a.max,b.max)+1;
    }
    return value(a.name+' '+op+' '+b.name,min,max,t=>fpBox(op,a.box(t),b.box(t)));
  }
  const v=walk(tree);
  guard('if (!('+v.name+' > -0x1p53 && '+v.name+' < 0x1p53)) return false;');
  emit(output+' = int64_t('+v.name+');');
  emit('return double('+output+') == '+v.name+';');
  const last=code.length-1;
  const box=outputBound([...vars],t=>{
    const [l,h]=v.box(t);
    if(canRemove&&(l<Number((1n<<52n)-bias.v)||h>Number(EXACT-bias.v)))canRemove=false;
    return [l,h];
  },()=>{canRemove=false});
  finish.push(()=>{
    if(!canRemove||!visited)return;
    parts.total=true;
    for(const i of remove)code[i]='';
    code[last]='        return true; // integral binary64 interval';
  });
  return ()=>{for(const x of vars)safe(x.r);visited=true;return box()};
}

function lower(f,direct,decimal){
  need(f.usesFinite&&f.mode==='finite'&&f.declaration==='int'&&plain(f)&&
       !f.service&&!f.unit&&!f.maybe&&!f.fields&&!f.deep&&!f.externalIO&&!f.resources&&
       !f.requires.length&&!f.when&&!f.assertions.length&&f.params.length&&f.params.length<=16);
  const matched=new Map(),code=[],finish=[],fresh=()=>'v'+serial++;
  let serial=0,budget=3000000,depth=0,space=0;
  const emit=x=>code.push('    '.repeat(depth)+x);
  const open=x=>{emit(x+' {');depth++};
  const close=()=>{depth--;emit('}')};
  const charge=(n=1)=>{budget-=n;need(budget>=0)};
  const env=new Map(),args=[],reads=['bool invalid = false;'],checks=[];
  function declare(scope,key,kind){
    need(!scope.has(key));
    const v={name:fresh(),kind};
    scope.set(key,v);
    return v;
  }
  for(const [i,p] of f.params.entries()){
    need(plain(p)&&p.type==='int'&&p.domain&&!p.changed);
    const v=declare(env,p.name,'arg'),[a,b]=p.domain;
    need(a>=0n);
    v.r=span(a,b);
    args.push(v.name);
    reads.push('int64_t '+v.name+'; if (!parse(argv['+(i+1)+'], '+v.name+', invalid)) return error("NumberFormatError");');
    checks.push(v.name+' < '+literal(a)+' || '+v.name+' > '+literal(b));
    if(p.floor!=null)checks.push(v.name+' < '+literal(p.floor));
    if(p.ceiling!=null)checks.push(v.name+' > '+literal(p.ceiling));
  }
  reads.push('if (invalid || '+checks.join(' || ')+') return error("InvalidError");');
  function index(v,i){
    const j=Number(exact(i.eval()));
    need(j>=0&&j<v.array);
    return j;
  }
  function integer(e,scope){
    need(plain(e));
    if(e.k==='num')return {code:literal(e.v),eval:()=>span(e.v)};
    if(e.k==='name'){
      const v=scope.get(e.name);need(v&&!v.array);
      return {code:v.name,eval:t=>t?.get(v)||v.r,dep:v.kind==='let'?v:false};
    }
    if(e.k==='index'){
      const v=scope.get(e.name),i=integer(e.index,scope);
      need(v?.array&&!e.top);
      return {code:v.name+'['+i.code+']',eval:()=>v.r[index(v,i)],dep:false};
    }
    need(e.k==='binary'&&['+','-','*','%'].includes(e.op));
    const a=integer(e.a,scope),b=integer(e.b,scope);
    const dep=a.dep===undefined?b.dep:b.dep===undefined||a.dep===b.dep?a.dep:false;
    return {code:'('+a.code+' '+e.op+' '+b.code+')',dep,
            eval:t=>intOp(e.op,a.eval(t),b.eval(t))};
  }
  function block(body,scope){
    const steps=body.map(s=>statement(s,scope));
    return ()=>{charge(steps.length);for(const step of steps)step()};
  }
  function statement(s,scope){
    need(plain(s)&&!s.act);
    if(s.k==='array'){
      need(!s.blank&&!s.cells&&Number.isSafeInteger(s.exact)&&s.exact>0&&s.type==='int['+s.exact+']');
      space+=s.exact;
      need(space<=8192);
      const init=integer(s.e,scope),v=declare(scope,s.name,s.k);
      v.array=s.exact;
      emit('int64_t '+v.name+'['+s.exact+'];');
      emit('for(int64_t &word : '+v.name+') word = '+init.code+';');
      return ()=>{charge(v.array);v.r=Array(v.array).fill(init.eval())};
    }
    if(s.k==='put'){
      const v=scope.get(s.name);need(v?.array&&!s.at?.top);
      const i=integer(s.index,scope),x=integer(s.e,scope);
      emit(v.name+'['+i.code+'] = '+x.code+';');
      return ()=>{v.r[index(v,i)]=x.eval()};
    }
    if(s.k==='var'||s.k==='let'){
      need(s.declaration==='int'&&!s.domain&&s.floor==null&&s.ceiling==null);
      const x=integer(s.e,scope),v=declare(scope,s.name,s.k);
      if(s.k==='let'&&x.dep){v.dep=x.dep;v.form=x.eval}
      emit((s.k==='let'?'const ':'')+'int64_t '+v.name+' = '+x.code+';');
      return ()=>{v.r=x.eval()};
    }
    if(s.k==='set'){
      const v=scope.get(s.name);need(v?.kind==='var');
      const x=integer(s.e,scope);
      emit(v.name+' = '+x.code+';');
      return ()=>{v.r=x.eval()};
    }
    if(s.k==='return'){
      const x=integer(s.e,scope);
      emit('return '+x.code+';');
      return ()=>{x.eval()};
    }
    if(s.k==='for'){
      need(!s.from&&Number.isSafeInteger(s.count)&&s.count>0&&s.count<=100000);
      const inner=new Map(scope),v=declare(inner,s.name,'index');
      const a=BigInt(s.start),b=a+BigInt(s.count);
      open('for (int64_t '+v.name+'='+literal(a)+'; '+v.name+' < '+literal(b)+'; ++'+v.name+')');
      const run=block(s.body,inner);close();
      return ()=>{charge(s.count);for(let i=a;i<b;i++){v.r=span(i);run()}};
    }
    if(s.k==='while'){
      const test=s.e;
      need(s.counter&&test.k==='binary'&&test.op==='<'&&plain(test)&&test.a.k==='name'&&
           plain(test.a)&&s.counter.name===test.a.name);
      const c=scope.get(test.a.name),bound=test.b;
      need(c?.kind==='var'&&(bound.k==='num'||bound.k==='name'&&scope.get(bound.name)?.kind==='arg'));
      const n=integer(bound,scope);
      const slot=code.length;emit('');
      open('while ('+c.name+' < '+n.code+')');
      const run=block(s.body,new Map(scope));close();
      finish.push(()=>{
        const out=matched.get(s.body.at(-2));
        if(out?.total)code[slot]=require('./finite-lanes')(s,scope,out,literal);
      });
      const live=[...scope.values()].filter(v=>v.kind==='array'||v.kind==='var');
      return ()=>{
        let saved;
        function merge(){
          for(const v of live)charge(v.array||1);
          if(!saved)saved=live.map(v=>v.array?v.r.slice():v.r);
          else for(let j=0;j<live.length;j++){
            const v=live[j];
            if(v.array)for(let i=0;i<v.array;i++)saved[j][i]=unite(saved[j][i],v.r[i]);
            else saved[j]=unite(saved[j],v.r);
          }
        }
        const [a,b]=n.eval();
        while(exact(c.r)<b){
          const before=exact(c.r);
          if(before>=a)merge();
          charge();run();
          need(exact(c.r)===before+1n);
        }
        if(saved){merge();live.forEach((v,i)=>{v.r=saved[i]})}
      };
    }
    need(s.k==='match'&&s.e.k==='call'&&s.e.name==='finite_int'&&plain(s.e)&&s.arms.length===2);
    const success=s.arms.find(a=>a.tag==='Ok'),failure=s.arms.find(a=>a.tag==='_');
    need(success&&failure&&failure.body.length===1&&failure.body[0].k==='return');
    const inner=new Map(scope),v=declare(inner,success.name,'result');
    emit('int64_t '+v.name+';');
    open('if ([&]() -> bool');
    const parts={statement:s,output:v.name};
    matched.set(s,parts);
    const result=island(s.e.args[0],scope,emit,fresh,v.name,code,finish,parts);
    depth--;open('}())');
    const start=code.length;
    const yes=block(success.body,inner);
    parts.body=code.slice(start);close();
    open('else');const no=block(failure.body,new Map(scope));close();
    return ()=>{v.r=result();no();yes()};
  }
  need(f.body.at(-1)?.k==='return'||f.body.at(-1)?.k==='match'&&
       f.body.at(-1).arms.every(a=>a.body.at(-1)?.k==='return'));
  open('static int64_t fp_program('+args.map(v=>'int64_t '+v).join(', ')+')');
  const prove=block(f.body,env);
  close();
  prove();
  for(const f of finish)f();
  reads.push('const int64_t answer=fp_program('+args.join(', ')+');',
    'return decimal_line(answer<0 ? uint64_t(0)-uint64_t(answer) : uint64_t(answer),answer<0);');
  const helpers=`
#pragma GCC optimize ("fp-contract=off")
using fp_vec = double __attribute__((vector_size(16)));
static inline double fp_root(double x) {
    return __builtin_ia32_sqrtsd(fp_vec{x,0.0})[0];
}
`;
  return direct(decimal+helpers+code.join('\n'),args.length+1,'\n    '+reads.join('\n    '));
}

module.exports=function finiteCli(f,direct,decimal){
  if(!f?.usesFinite)return null;
  try{return lower(f,direct,decimal)}
  catch(e){if(e===decline)return null;throw e}
};
