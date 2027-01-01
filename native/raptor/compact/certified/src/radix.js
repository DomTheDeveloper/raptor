'use strict';

// Factor independent digit reductions into a small table of consecutive digits.
// The only loop-carried state allowed beyond the quotient and the reduction is
// a bit toggled every step. An even chunk width then restores its initial phase.
const skip=Symbol('not a digit reduction');
const need=ok=>{if(!ok)throw skip};
const plain=x=>x&&!x.flow&&!x.num&&!x.wraps&&!x.within&&!x.fit&&!x.check&&!x.act;
const op=(e,k)=>plain(e)&&e.k==='binary'&&e.op===k;
const ref=(e,n)=>plain(e)&&e.k==='name'&&e.name===n;
const num=(e,n)=>plain(e)&&e.k==='num'&&e.v===n;
const local=s=>plain(s)&&s.k==='var'&&s.type==='int'&&s.declaration==='int'&&
  !s.domain&&!s.nonzero&&s.floor==null&&s.ceiling==null;
const set=(s,n)=>plain(s)&&s.k==='set'&&s.name===n;
const small=x=>{need(x>=0n&&x<=65535n);return x};

module.exports=function radix(fn,env,line,lit){
  const {body}=fn,loop=body.at(-2),ret=body.at(-1);
  if(fn.service||fn.fields||fn.maybe||fn.externalIO||!plain(fn)||fn.type!=='int'||
     fn.params.some(p=>p.type!=='int'||!plain(p))||![4,5].includes(body.length)||
     !plain(loop)||loop.k!=='while'||!plain(ret)||ret.k!=='return')return false;
  try{
    const [input,acc]=body,extra=body.length===5?body[2]:null;
    const names=new Set(fn.params.map(p=>p.name));
    function declare(s){
      need(local(s)&&!names.has(s.name));
      names.add(s.name);
    }
    declare(input);declare(acc);
    const x=input.name,a=acc.name;
    function parameter(e){
      need(plain(e)&&e.k==='name'&&fn.params.some(p=>p.name===e.name));
      const v=env.get(e.name);
      need(v&&v.lo>=0n&&v.hi<=4294967295n);
      return v;
    }
    const n=parameter(input.e);
    need(op(loop.e,'>')&&ref(loop.e.a,x)&&num(loop.e.b,0n)&&ref(ret.e,a));
    const steps=loop.body.slice(),advance=steps.pop();
    need(set(advance,x)&&op(advance.e,'/')&&ref(advance.e.a,x));
    const base=advance.e.b.v;
    need(num(advance.e.b,base)&&base>=2n&&base<=16n&&n.hi>=base);
    let phase,selector;
    if(extra){
      declare(extra);
      if(op(extra.e,'%')&&num(extra.e.b,base))selector=parameter(extra.e.a);
      else{
        const toggle=steps.pop();
        need((num(extra.e,0n)||num(extra.e,1n))&&set(toggle,extra.name)&&
          op(toggle.e,'-')&&num(toggle.e.a,1n)&&ref(toggle.e.b,extra.name));
        phase=extra.e.v;
      }
    }

    // Resolve every expression and both sides of a branch before evaluating
    // the finite digit alphabet. No expression may read the running total,
    // the entire quotient, a previous scratch value or an arbitrary input.
    let digit,key,temp,scratch,readsDigit=false;
    const remainder=e=>op(e,'%')&&ref(e.a,x)&&num(e.b,base);
    function expr(e){
      if(remainder(e)){readsDigit=true;return ()=>digit}
      if(extra&&ref(e,extra.name))return ()=>key;
      if(scratch&&ref(e,scratch.name))return ()=>temp;
      need(plain(e));
      if(e.k==='num'){const v=small(e.v);return ()=>v}
      need(e.k==='binary');
      const l=expr(e.a),r=expr(e.b);
      switch(e.op){
        case '+':return ()=>small(l()+r());
        case '-':return ()=>small(l()-r());
        case '*':return ()=>small(l()*r());
        case '==':return ()=>l()===r()?1n:0n;
        case '!=':return ()=>l()!==r()?1n:0n;
        case '>':return ()=>l()>r()?1n:0n;
        case '<':return ()=>l()<r()?1n:0n;
        default:throw skip;
      }
    }
    function transform(stmts){
      const ops=stmts.map(s=>{
        need(plain(s));
        const read=expr(s.e);
        if(s.k==='if'){
          const yes=transform(s.yes),no=transform(s.no);
          return ()=>read()?yes():no();
        }
        need(scratch&&set(s,scratch.name));
        return ()=>{temp=read()};
      });
      return ()=>{for(const f of ops)f()};
    }
    if(local(steps[0])){
      scratch=steps.shift();declare(scratch);
      need(remainder(scratch.e));
    }
    let update=steps.pop(),guard=()=>1n,kind,term;
    const prepare=transform(steps);
    need(plain(update));
    if(update.k==='if'){
      const branch=update;
      need(branch.no.length===0&&branch.yes.length===1);
      update=branch.yes[0];
      need(set(update,a));
      if(op(branch.e,'>')&&ref(branch.e.b,a)&&scratch&&
         ref(branch.e.a,scratch.name)&&ref(update.e,scratch.name)){
        kind='max';term=()=>temp;
      }else guard=expr(branch.e);
    }
    if(!kind){
      need(set(update,a)&&ref(update.e.a,a));
      kind=update.e.op;
      need((kind==='+'||kind==='*')&&op(update.e,kind));
      term=expr(update.e.b);
    }
    const identity=kind==='*'?1n:0n;
    need((scratch||readsDigit)&&num(acc.e,identity));
    const combine=(v,w)=>kind==='max'?(v>w?v:w):kind==='*'?v*w:v+w;

    // Allow 10 Ki entries with a selector to eliminate another quotient. If omitting leading zero
    // digits changes the result, keep a second table for the highest chunk
    // (including the empty input). Lower chunks always consume every digit.
    const rows=selector?base:1n;
    let width=0n,size=1n;
    const stride=phase==null?1n:2n,step=base**stride;
    while(size*step*rows<=(selector?10240n:1024n)){size*=step;width+=stride}
    need(width>=2n);
    const full=[],short=[];
    let largest=identity;
    for(let row=0n;row<rows;row++)for(let i=0n;i<size;i++){
      let q=i,v=identity,prefix=identity;
      for(let pos=0n;pos<width;pos++){
        digit=temp=q%base;
        key=selector?row:phase==null?0n:phase^(pos&1n);
        prepare();
        if(guard())v=small(combine(v,term()));
        if(q>0n)prefix=v;
        q/=base;
      }
      full.push(v);
      if(v>largest)largest=v;
      short.push(prefix);
      if(prefix>largest)largest=prefix;
    }
    const padded=full.some((v,i)=>v!==short[i]);
    // When the upper bound crosses S² only by one top digit group, a
    // third quotient is unnecessary. Permit the single high index S;
    // its complete unpadded value is generated by the same evaluator.
    // Even widths preserve an alternating phase at this split.
    if(!selector && n.hi>size && n.hi<size*(size+1n) && n.hi>=size*size){
      let q=size, top=identity, pos=0n;
      while(q){
        digit=temp=q%base;
        key=phase==null?0n:phase^(pos&1n);
        prepare();
        if(guard())top=small(combine(top,term()));
        q/=base;
        pos++;
      }
      if(top>largest)largest=top;
      need(combine(largest,largest)<=9223372036854775807n);
      const table=padded?full.concat(short,top):full.concat(top);
      line('static constexpr '+(largest<=255n?'uint8_t':'uint16_t')+' radixTable[] = {'+table.join(',')+'};');
      line('const uint32_t radixN = uint32_t('+n.id+');');
      line('const uint32_t radixHigh = radixN / '+size+'u, radixLow = radixN % '+size+'u;');
      const low='radixTable[radixLow'+(padded?' + (radixHigh ? 0u : '+size+'u)':'')+']';
      const high='radixTable[radixHigh'+(padded?' + '+size+'u':'')+']';
      const code=kind==='max'?'std::max<int64_t>('+low+', '+high+')':kind==='*'?'int64_t('+low+') * '+high:low+' + '+high;
      line('const int64_t foldResult = '+code+';');
      return true;
    }
    const table=padded?full.concat(short):full;
    // All terms are nonnegative and the largest factor is at least one.
    // The same upper bound therefore covers every partial reduction.
    let bound=identity,code=lit(identity);
    for(let place=1n;place<=n.hi;place*=size){
      bound=combine(bound,largest);
      need(bound<=9223372036854775807n);
      const offset=padded&&place*size<=n.hi?'(radixN < '+place*size+'u ? '+full.length+'u : 0u) + ':
        padded?full.length+'u + ':'';
      const part='radixTable['+(selector?'radixRow + ':'')+offset+'(radixN / '+place+'u) % '+size+'u]';
      code=kind==='max'?'std::max<int64_t>('+code+', '+part+')':code+' '+kind+' '+part;
    }
    line('static constexpr '+(largest<=255n?'uint8_t':'uint16_t')+' radixTable[] = {'+table.join(',')+'};');
    line('const uint32_t radixN = uint32_t('+n.id+');');
    if(selector)line('const uint32_t radixRow = uint32_t('+selector.id+') % '+base+'u * '+size+'u;');
    // For reductions with three or more groups, a small input needs no division when all omitted higher groups
    // combine as the identity. All input and result guards still apply.
    if(!selector&&!padded&&table[0]===identity&&n.hi>=size*size)
      code='radixN < '+size+'u ? radixTable[radixN] : '+code;
    line('const int64_t foldResult = '+code+';');
    return true;
  }catch(e){
    if(e===skip)return false;
    throw e;
  }
};
