'use strict';
// Add --native to compile one executable per distinct contract with C++17 and GMP.
const assert=require('node:assert/strict');
const cp=require('node:child_process'),fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const R=require('../src/errors'),emit=require('../src/emit');
const native=process.argv.includes('--native');
const dir=native?fs.mkdtempSync(path.join(os.tmpdir(),'raptor-lengths-')):null;
const huge='9223372036854775809'; // Exercise the arbitrary-precision fallback.
const arrays=[[],[0],[1,2],[1,2,3],[0,9,1,2],[1,2,3,4,5],[0,1,2,10],[huge,0,0,0],[huge,1,2,3,4]];
const strings=['','a','ab','abc','abcd','abcde','éé','ééé']; // UTF-8 byte lengths
let vmCases=0,nativeCases=0;

function build(code){
  fs.writeFileSync(path.join(dir,'check.cpp'),code);
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined',
    '-fsanitize-undefined-trap-on-error','check.cpp','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
}
function compare(type,forms,lengthError,requirement=''){
  let kernel;
  for(const annotation of forms){
    const pre=requirement?'    require len(xs) '+requirement+'\n':'';
    const source='def measure(xs: '+annotation+'):\n'+pre+'    return sum(xs) + len(xs)\n';
    const result=emit(source);
    assert.ok(result.ok,result.message);
    assert.equal(result.fast,true,source);
    if(kernel===undefined)kernel=result.code;
    else assert.equal(result.code,kernel,source);
    const run=native&&annotation===forms.at(-1);
    if(run)build(result.code);
    for(const row of type==='text'?strings:arrays){
      const xs=type==='text'?[...Buffer.from(row)]:row;
      const error=lengthError(xs.length)||(type==='int{0..9}'&&xs.some(x=>BigInt(x)>9n)&&'InvalidError');
      const expected=error||xs.reduce((n,x)=>n+BigInt(x),BigInt(xs.length));
      const vm=R.run(source,[row]);
      const input=type==='text'?row:'['+row.join(',')+']';
      assert.equal(vm.ok?vm.value:vm.code,expected,source+input);
      vmCases++;
      if(!run)continue;
      const p=cp.spawnSync(path.join(dir,'check'),[input],{encoding:'utf8'});
      assert.deepEqual([p.status,p.stdout,p.stderr],vm.ok?[0,vm.value+'\n','']:[1,'',vm.code+'\n'],source+input);
      nativeCases++;
    }
  }
}
try{
  for(const type of ['int','int{0..9}','text']){
    compare(type,[type+'[=4]','Array('+type+', 2 ** 2)','Array('+type+', 4)'],n=>n!==4&&'InvalidError');
    compare(type,[type+'[4]','Buffer('+type+', 5 - 1)','Buffer('+type+', 2 * 2)','Buffer('+type+', 4)'],n=>n>4&&'CapacityError');
  }
  // An unsized argument already has the language's 1,000,000-element ceiling.
  const any=['int[]','Buffer(int, 1000000)'];
  compare('int',any,n=>n<2&&'InvalidError','>= 2');
  compare('int',any,n=>n<=1&&'InvalidError','> 1');
  compare('int',any,n=>n===2&&'InvalidError','!= 2');
  compare('int',any,n=>n!==0&&'InvalidError','== 0');
}finally{if(dir)fs.rmSync(dir,{recursive:true,force:true})}
console.log('PASS array length checks and equivalent generated code,',vmCases,'VM cases,',nativeCases,'native cases');
