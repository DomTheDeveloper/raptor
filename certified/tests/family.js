'use strict';
// This tests the actual compiler and physical CPU. The two proof kernels
// independently cover the same family without relying on enumeration.
const abi=require('../src/artifact.js'),A=require('node:assert/strict');
const fs=require('node:fs'),os=require('node:os'),p=require('node:path'),cp=require('node:child_process');
const tmp=fs.mkdtempSync(p.join(os.tmpdir(),'family-'));
const source=(a,b)=>'def calibrate(x: int) -> int:\n    require x >= 0\n    require x <= 65535\n    ensure result == x * '+a+' + '+b+'\n    return x * '+a+' + '+b+'\n';
try {
 const packed=['.text','.globl start_family','.p2align 4','start_family:'];
 let n=0;
 for(let a=0;a<=127;a++)for(let b=0;b<=127;b++){
  const s=source(a,b);
  const {bytes,lowered}=abi.gen(s,{});
  A.equal(bytes.toString('hex'),'486bc7'+a.toString(16).padStart(2,'0')+'4883c0'+b.toString(16).padStart(2,'0')+'c3');
  A.match(lowered.code,/jmp raptor_proved/);
  A.equal(abi.kernel(s.replace('return x * '+a,'return x * '+(a+1))),null);
  A.equal(abi.kernel(s+' '),null);
  packed.push('    .byte '+[...bytes].join(','),'    .p2align 4');n++;
 }
 packed.push('.section .note.GNU-stack,"",@progbits','');
 fs.writeFileSync(p.join(tmp,'family.s'),packed.join('\n'));
 fs.writeFileSync(p.join(tmp,'check.c'),`
#include <stdint.h>
#include <stdio.h>
extern const unsigned char start_family[];
typedef uint64_t (*leaf)(uint64_t);
int main(void){
 uint64_t checked=0, checksum=0;
 for (uint64_t a=0;a<=127;++a)for(uint64_t b=0;b<=127;++b) {
   leaf f=(leaf)(start_family+(a*128+b)*16);
   for(uint64_t x=0;x<=65535;++x){
     uint64_t got=f(x);
     if(got!=x*a+b)return 1;
     checked++;checksum+=got;
   }
 }
 if(checked!=1073741824ULL)return 2;
 printf("PASS %llu physical x86-64 calls over all admitted inputs and coefficient pairs. Sum %llu.\\n",(unsigned long long)checked,(unsigned long long)checksum);
 return 0;
}
`);
 cp.execFileSync('gcc',['-O3','-no-pie','family.s','check.c','-o','check'],{cwd:tmp});
 console.log('PASS',n,'canonical compiled byte strings and',n*2,'refused grammar mutations.');
 cp.execFileSync(p.join(tmp,'check'),[],{stdio:'inherit',timeout:90000});
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
