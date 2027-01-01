'use strict';
// Batch a proved, total finite conversion fed by independent integer loads.
// The result consumer stays scalar and runs in source order. Loads cannot
// observe any arrays written by the consumer. Scalar code handles the tail.
const miss=Symbol('not an independent map');
function need(p){if(!p)throw miss}
module.exports=function lanes(s,scope,parts,literal){
  try{
    const k=s.counter.name,idx=scope.get(k).name,end=s.e.b,inc=s.body.at(-1),match=s.body.at(-2);
    need(end.k==='num'&&end.v>=8n&&end.v<1000000n&&parts&&match===parts.statement);
    need(inc.k==='set'&&inc.name===k&&inc.e.k==='binary'&&inc.e.op==='+'&&
      inc.e.a.k==='name'&&inc.e.a.name===k&&inc.e.b.k==='num'&&inc.e.b.v===1n);
    const puts=match.arms.find(a=>a.tag==='Ok').body;
    need(puts.length&&puts.every(e=>e.k==='put'));
    const writes=new Set(puts.map(e=>e.name)),vars=new Map(),body=[];
    const plus=(x,y,o)=>'('+x+' '+o+' '+y+')';
    function integer(e){
      if(e.k==='num')return '(Int8{} + '+literal(e.v)+')';
      if(e.k==='name'){need(vars.has(e.name));return vars.get(e.name)}
      if(e.k==='index'){
        need(!writes.has(e.name)&&e.index.k==='name');
        const input=scope.get(e.name),key=scope.get(e.index.name);
        need(input?.array&&key);
        if(e.index.name===k){
          const tmp='read'+body.length;
          body.push('Int8 '+tmp+'; __builtin_memcpy(&'+tmp+', '+input.name+'+'+idx+', sizeof(Int8));');
          return tmp;
        }
        need(key.kind==='index'||key.kind==='arg'||key.kind==='let');
        return '(Int8{} + '+input.name+'['+key.name+'])';
      }
      need(e.k==='binary'&&['+','-','*'].includes(e.op));
      return plus(integer(e.a),integer(e.b),e.op);
    }
    function fp(e){
      if(e.k==='num')return '(Real8{} + double('+literal(e.v)+'))';
      if(e.k==='call'){
        if(e.name==='real')return '__builtin_convertvector('+integer(e.args[0])+',Real8)';
        need(e.name==='sqrt');
        return '__builtin_ia32_sqrtpd512_mask('+fp(e.args[0])+', Real8{}, 255, 4)';
      }
      need(e.k==='binary'&&['+','-','*','/'].includes(e.op));
      return plus(fp(e.a),fp(e.b),e.op);
    }
    for(const x of s.body.slice(0,-2)){
      need(x.k==='let');
      const id='batch'+vars.size;
      body.push('const Int8 '+id+' = '+integer(x.e)+';');
      vars.set(x.name,id);
    }
    body.push('const Int8 output8 = __builtin_convertvector('+fp(match.e.args[0])+',Int8);');
    return [
      '#if defined(__AVX512DQ__) && defined(__AVX512F__)',
      'while ('+idx+' >= 0 && '+idx+' <= '+(end.v-8n)+') {',
      '    using Int8 = int64_t __attribute__((vector_size(64)));',
      '    using Real8 = double __attribute__((vector_size(64)));',
      ...body.map(x=>'    '+x),
      '    for (int lane=0; lane<8; ++lane, ++'+idx+') {',
      '        const int64_t '+parts.output+'=output8[lane];',
      ...parts.body,
      '    }','}','#endif'
    ].join('\n');
  }catch(e){if(e===miss)return '';throw e}
};
