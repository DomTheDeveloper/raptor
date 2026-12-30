'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const cp=require('node:child_process'),R=require('../certified/src/engine'),emit=require('../certified/src/emit');
const tmp=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'raptor-reductions-'));
const fold=require('../certified/src/reductions');
const source=(step,update,max=1000000,init='n')=>'halt def count(n: int[0..'+max+']) -> int:\n'+
  '    var x = '+init+'\n    var s = 0\n    while x > 0:\n        s = '+update+
  '\n        x = x '+step+'\n    return s\n';
let program='#include <stdint.h>\n#include <stdlib.h>\nint main() {\n',n=0;
try{
  function compare(step,update,max=1000000,init='n'){
    const src=source(step,update,max,init);
    const fn=R.compile(src)[0];
    const lines=[];
    assert(fold(fn,new Map([['n',{id:'n',lo:0n,hi:BigInt(max)}]]),x=>lines.push(x)),src);
    program+='for(uint64_t n=0;n<='+max+';n+=(n<5000?1:1+(n/700))){\n'+lines.join('\n')+
      '\nuint64_t x='+init+',s=0;while(x>0){s='+update+';x=x '+step+';}if(s!=foldResult)abort();}\n';
    n++;
  }
  for(const base of [2,3,7,10,16]){
    const max=base===3?50000:base===16||base===10?4294967295:1000000;
    compare('/ '+base,'s + x % '+base,max);
    if(base!==2)compare('/ '+base,'s * '+base+' + x % '+base,max);
  }
  compare('- 1','s + x',1000000,'n % 1001');
  compare('- 1','s + x * x',1000000,'n % 1001');
  for(const bad of [source('/ 3','s + x % 2'),source('- 1','s + x * x',1000001),
    source('/ 10','s * 9 + x % 10'),source('/ 10','s + x % 10').replace('s = 0','s = 1')]){
    assert(!fold(R.compile(bad)[0],new Map([['n',{id:'n',lo:0n,hi:1000001n}]]),()=>{}));
  }
  const hot=emit(source('/ 2','s + x % 2'));
  assert(hot.ok&&hot.code.includes('__builtin_popcount('));
  const bin=path.join(tmp,'check');
  cp.execFileSync('g++',['-x','c++','-std=c++17','-O2','-fsanitize=undefined','-fno-sanitize-recover=all','-o',bin,'-'],{input:program+'}\n'});
  cp.execFileSync(bin);
  console.log(n+' scalar specializations passed reference loops and four near misses were refused');
}finally{fs.rmSync(tmp,{recursive:true,force:true});}
