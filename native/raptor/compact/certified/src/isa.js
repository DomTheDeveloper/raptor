'use strict';
// Inspect a checked program and stage requested artifacts for the driver.
// Saved graphs are outputs only. Rebuild from source before selecting code.
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const digest=x=>crypto.createHash('sha256').update(x).digest('hex');
// Each cache belongs to a caller. Failed updates leave it intact.
const incremental=`
class RaptorOrbitCell {
    int64_t first=0, second=0, last=0;
    bool valid=false;
public:
    bool update(int64_t a, int64_t b, int64_t* out, bool* reused=nullptr) {
        if (!out) return false;
        const bool hit = valid && a==first && b==second;
        if (!hit) {
            int64_t value;
            if (!raptor_run_try(a,b,&value)) return false;
            first=a; second=b; last=value; valid=true;
        }
        *out=last;
        if (reused) *reused=hit;
        return true;
    }
};
`;
function inspect(src,dir,options){
  const program=require('./engine').take(src),entry=program.at(-1);
  const detail={trace:true},spec=require('./orbitplan')(entry,program);
  const files={};
  const data={schema:1,entry:entry.name,parameters:entry.params.map(p=>p.name),source_sha256:digest(src)};
  const emit=(name,body)=>{
    files[name]=digest(body);
    fs.writeFileSync(path.join(dir,name),body,{flag:'wx'});
  };
  const header=require('./fast')(program,'raptor_run',false,null,detail);
  delete detail.trace;
  const bounded=header&&detail.kind==='orbit-fold';
  if(options.header){
    if(!header)throw Error('No checked word kernel for this entry');
    emit('kernel.hpp',header+(bounded?incremental:''));
  }
  if(spec){
    data.graph_sha256=digest(JSON.stringify(spec));
    data.instruction=spec.result==='state'?'STATE.ADVANCE':'ORBIT.SUM';
    data.lowering=bounded?detail:{kind:'ordinary',reason:'orbit CPU budget'};
    data.rv64={opcode:'custom-0',funct3:0,funct7:0,rs1:spec.count,rs2:spec.seed,
      rd:'result',specialized:true};
    if(options.spec||options.native)emit('graph.json',JSON.stringify(spec)+'\n');
    if(options.rtl)emit('unit.v','// Raptor graph '+data.graph_sha256+'\n'+require('./orbitrtl')(spec));
    if(options.asm){
      const regs=entry.params[0].name===spec.count?'a0, a1':'a1, a0';
      emit('unit.S',['# Raptor graph '+data.graph_sha256,
        '# In-domain arguments in source order. Requires the matching custom-0 unit.',
        '.text','.p2align 2','.globl raptor_orbit','.type raptor_orbit,@function',
        'raptor_orbit:','  .insn r 0x0b, 0, 0, a0, '+regs,'  ret',
        '.size raptor_orbit, .-raptor_orbit',''].join('\n'));
    }
    if(options.native){
      if(!bounded)throw Error('Native orbit table exceeds the supported budget');
      emit('default.hpp',header);
      for(const variant of ['compact','common','division','uniform'])
        emit(variant+'.hpp',require('./orbit').compile(program,'raptor_run',null,null,variant));
    }
  }else{
    if(options.rtl||options.spec||options.asm)throw Error('Expected a closed finite-state orbit');
    const byte=entry.params.length===2&&program.length===1&&
      entry.params.every(x=>['u8','i8'].includes(x.declaration));
    if(header&&detail.instruction==='MATCH.MANY'&&entry.params[0].declaration==='u8'){
      data.instruction='MATCH.MANY';
      data.lowering=detail;
      if(options.native){
        const result=require('./freeze').evaluate({...entry,declaration:'int'},Array.from({length:256},(_,x)=>[BigInt(x)]),200000);
        if(!result||result.values.some(y=>y<0n||y>255n))
          throw Error('In-place classification needs one byte of output per input');
        data.operation='MEM.TRANSFORM';
        emit('transform.cpp',`#include <stdint.h>
#include <stddef.h>
extern "C" bool raptor_transform(uint8_t *data, size_t n) {
  if (!data && n) return false;
  static constexpr uint8_t labels[256]={${result.values.join(',')}};
  for (size_t i=0;i<n;i++) data[i]=labels[data[i]];
  return true;
}
`);
        emit('expected.bin',Buffer.from(result.values.map(Number)));
      }
    }else if(byte){
      data.instruction=options.sum?'FILTER.REDUCE':'PACK.EVAL';
      if(options.native)throw Error('Use raptor build for byte pairs. Native byte-pair ISA export is unavailable in this preview.');
      data.domain='byte-pair';
    }else{
      const cli=require('./standalone')(src,true);
      const frozen=cli?.frozen;
      data.instruction=({'stdout':'OUTPUT.CONST','stdout-table':'OUTPUT.TABLE',
        'constant-calls':'FUSED.CALL'})[frozen?.kind]||detail.instruction||
        (detail.kind==='cycle-jump'?'CYCLE.JUMP':detail.kind==='polynomial-jump'?
        (detail.recursive?'RECUR.JUMP':'LOOP.FOLD'):header?'WORD':'GENERAL');
      data.lowering=frozen||detail;
      if(options.native)throw Error('Use raptor build for this entry. Native ISA export supports orbit kernels and in-place byte classifiers');
    }
  }
  if(options.sum&&data.domain!=='byte-pair')throw Error('--sum requires a byte-pair kernel');
  return {...data,files};
}
module.exports=inspect;
if(require.main===module){
  try{
    const [file,dir,opts]=process.argv.slice(2);
    const info=inspect(fs.readFileSync(file,'utf8'),dir,JSON.parse(opts));
    console.log(JSON.stringify(info,(_,v)=>typeof v==='bigint'?String(v):v));
  }catch(e){console.error(e.diagnostic?.message||e.message||String(e));process.exitCode=1}
}
