'use strict';
// Optional fast process entry. Failure always resumes the regular program
// with the original argv. Only one pure and non-recursive call is attempted.
const fs=require('node:fs'), E=require('./engine'), fast=require('./fast');
const header=name=>fs.readFileSync(__dirname+'/'+name,'utf8');
module.exports=function early(source) {
  const functions=fast.withContracts(E.take(source)), f=functions.at(-1);
  if(!f||f.type!=='int'||f.fields||f.unit||f.maybe||!f.params.length||
     functions.some(g=>g.deep||g.service||g.externalIO||g.usesFinite||
       g.mode!=='finite'||g.resources?.groups||g.when||g.assertions.length||
       g.effectContract?.inferred?.length))return null;
  const product=require('./decimal-product')(functions,header);
  if(product)return product;
  const statements=[],args=[];
  let bytes=0;
  for(const [i,p] of f.params.entries()){
    const arg='argv['+(i+1)+']', x='arg'+i;
    if(p.type==='int'){
      if(fast.unsigned(p))return null;
      statements.push('const char *p'+i+' = '+arg+'; int64_t '+x+';',
        'if (!read_signed(p'+i+', '+x+') || *p'+i+') return -1;');
      args.push(x);
    }else if(/^text(?:\[\d+\])?$/.test(p.type)&&!p.changed){
      const n='len'+i, capacity=p.type.match(/\d+/)?.[0]||'2147483647';
      statements.push('const size_t '+n+'=byte_length('+arg+');',
        'if ('+n+(p.exact?' != '+p.exact:' > '+capacity)+') return -1;');
      args.push('reinterpret_cast<const uint8_t*>('+arg+')');
      if(!p.exact)args.push('int64_t('+n+')');
    }else if(/^int\[\d+\]$/.test(p.type)&&!p.cells&&!p.changed&&!p.exact){
      const n=Math.min(Number(p.type.match(/\d+/)[0]),8192);
      if(!n || fast.cell(p).type!=='int64_t')return null;
      bytes+=n*8;
      statements.push('static int64_t '+x+'['+n+']; int64_t len'+i+';',
        'if (!read_vector('+arg+', '+x+', len'+i+')) return -1;');
      args.push(x,'len'+i);
    }else return null;
  }
  const info={early:true,bytes};
  let kernel=fast(functions,'raptor_run',false,null,info);
  if(!kernel||info.bytes>512*1024||/\b(?:new|throw|static_cast_pointer|malloc|stackSpent)\b|std::(?:vector|unique_ptr|make_shared)/.test(kernel))return null;
  kernel=kernel.replace(/^#include <(?:vector|memory)>$/gm,'').replaceAll('std::fill_n(','early_fill(');
  const wide=fast.unsigned(f);
  return header('early.h').replace('#include "linux_cli.h"',()=>header('linux_cli.h'))+'\n'+kernel+
    '\nextern "C" __attribute__((used,hot)) int raptor_attempt(long argc,char **argv){\n'+
    '    if (argc != '+(f.params.length+1)+') return -1;\n    '+statements.join('\n    ')+'\n'+
    '    '+(wide?'uint64_t':'int64_t')+' value;\n'+
    '    if (!raptor_run_try('+args.join(', ')+', &value)) return -1;\n'+
    (wide?'    return decimal_line(value,false);':'    const uint64_t bits=uint64_t(value);\n    return decimal_line(value<0?uint64_t(0)-bits:bits, value<0);')+'\n}\n';
};
