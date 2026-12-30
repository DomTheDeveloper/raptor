'use strict';
// Every production executable includes a replayable build receipt. Programs
// whose execution may require unbounded storage stay in the research VM.
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const {spawnSync}=require('node:child_process');
const R=require('./engine.js'),asm=require('./asm.js');
const digest=b=>crypto.createHash('sha256').update(b).digest('hex');
function fail(code,message){throw Object.assign(new Error(message),{code})}
function validate(b,msg){if(!b)fail('CertificateError',msg)}
function command(file,args,input){
 const r=spawnSync(file,args,{input,maxBuffer:4<<20,encoding:'utf8'});
 if(r.error||r.status!==0)fail('BuildError',r.error?.message||r.stderr||r.stdout||file+' failed.');
 return r.stdout;
}
function kernel(src){
 const m=/^(?:halt )?def calibrate\(x: int\) -> int:\n    require x >= 0\n    require x <= 65535\n    ensure result == x \* (0|[1-9][0-9]?[0-9]?) \+ (0|[1-9][0-9]?[0-9]?)\n    return x \* \1 \+ \2\n$/.exec(src);
 return m&&m[0]===src&&+m[1]<=127&&+m[2]<=127 ? Buffer.from([72,107,199,+m[1],72,131,192,+m[2],195]) : null;
}
function image(buf){
 const u64=i=>Number(buf.readBigUInt64LE(i)),u32=i=>buf.readUInt32LE(i),u16=i=>buf.readUInt16LE(i);
 validate(buf.subarray(0,6).toString('hex')==='7f454c460201'&&u16(16)===2&&u16(18)===62,'Expected a static Linux x86-64 image.');
 let pages=new Set(),loads=[],stackFlag=false;
 for(let i=0;i<u16(56);i++){
  const h=u64(32)+i*u16(54),kind=u32(h),flags=u32(h+4);
  validate(kind!==2&&kind!==3,'Dynamic linking is outside the certified target.');
  if(kind===0x6474e551)stackFlag=!(flags&1);
  if(kind!==1)continue;
  const addr=u64(h+16),size=u64(h+40),offset=u64(h+8),bytes=u64(h+32);
  validate(!(flags&2)&&bytes<=size&&offset+bytes<=buf.length&&size<16*1024*1024,'Invalid load segment or writable data segment.');
  for(let p=Math.floor(addr/4096);p<Math.ceil((addr+size)/4096);p++)pages.add(p);
  loads.push({addr,size,offset,bytes,flags});
 }
 validate(stackFlag&&loads.some(p=>p.flags&1&&u64(24)>=p.addr&&u64(24)<p.addr+p.bytes),'Missing executable entry or non-executable stack.');
 const section=i=>u64(40)+u16(58)*i;
 const strings=u64(section(u16(62))+24);
 let verified=null;
 for(let i=0;i<u16(60);i++){
  const h=section(i),n=strings+u32(h);
  if(buf.toString('ascii',n,buf.indexOf(0,n))!=='.verified')continue;
  const addr=u64(h+16),offset=u64(h+24),bytes=u64(h+32);
  validate(!verified&&bytes===9&&loads.some(p=>p.flags&1&&offset>=p.offset&&offset+bytes<=p.offset+p.bytes&&p.addr+offset-p.offset===addr),'Proof section is outside executable mapping.');
  verified={address:addr,hex:buf.subarray(offset,offset+bytes).toString('hex')};
 }
 return {loads,imageBytes:pages.size*4096,verified};
}
function gen(src,options){
 const check=R.check(src);
 if(!check.ok)fail(check.code,check.message);
 if(!options||Array.isArray(options)||typeof options!=='object')fail('ProfileError','Supply a deployment object.');
 for(const k of Object.keys(options))if(!['bounds','maxStackBytes','maxImageBytes'].includes(k))fail('ProfileError','Unknown deployment key '+k+'.');
 const bounds=options.bounds??{};
 validate(typeof bounds==='object'&&!Array.isArray(bounds),'Expected deployment bounds by parameter name.');
 const lowered=asm(src,bounds);
 if(!lowered.ok)fail('MemoryProofError',lowered.code+' at line '+lowered.line+'. '+lowered.message);
 const bytes=kernel(src), info=lowered.report;
 if(bytes){
  // Only the .verified leaf is formally proved. The shell admits exactly
  // the deployment interval or its explicitly requested subrange.
  const arg=info.parameters[0];
  const runtime=fs.readFileSync(path.join(__dirname,'linux64.s'),'utf8');
  lowered.code='.equ RAPTOR_ARITY, 1\n'+runtime+'\n'+[
   '.text','raptor_kernel:','    movq (%rdi), %rdi','    cmpq $'+arg.lo+', %rdi','    jb .Lbad',
   '    cmpq $'+arg.hi+', %rdi','    ja .Lbad','    xorl %edx, %edx','    jmp raptor_proved',
   '.Lbad:','    movl $1, %edx','    ret','.section .verified,"ax",@progbits','.globl raptor_proved',
   '.type raptor_proved,@function','raptor_proved:','    .byte '+[...bytes].join(','),
   '.size raptor_proved, .-raptor_proved',''].join('\n');
  info.kernelFrameBytes=0;
 }
 return {lowered,bytes,check};
}
function artifact(source,dest,options={},opt={}){
 const verify=!!opt.verify, certPath=dest+'.cert.json';
 const original=fs.readFileSync(source),text=original.toString('utf8');
 validate(Buffer.from(text).equals(original),'Source must be UTF-8.');
 // With the numbers from a Rust file written in, so the receipt covers them as well.
 const src=require('./bring.js')(text,source);
 const saved=verify?JSON.parse(fs.readFileSync(certPath,'utf8')):null;
 if(verify)options=saved.profile;
 if(!verify&&(fs.lstatSync(dest,{throwIfNoEntry:false})||fs.lstatSync(certPath,{throwIfNoEntry:false})))
  fail('ExistsError','Use a fresh output path.');
 const {lowered,bytes,check}=gen(src,options);
 if(opt.proved&&!bytes)fail('ProofSubsetError','Use a canonical calibration function with two constants in 0..127.');
 const d=fs.mkdtempSync(path.join(verify?require('node:os').tmpdir():path.dirname(path.resolve(dest)),'.raptor-'));
 try{
  const exe=path.join(d,'program'),obj=path.join(d,'kernel.o'),side=path.join(d,'receipt');
  command('as',['--64','-o',obj,'-'],lowered.code);
  command('ld',['--build-id=none','-m','elf_x86_64','-z','noexecstack','-s','-o',exe,obj]);
  const buf=fs.readFileSync(exe),img=image(buf);
  if(verify)validate(fs.readFileSync(dest).equals(buf),'The executable differs from an independent rebuild.');
  const report=lowered.report;
  const stackAudit=require('./stack.js')(command('objdump',['-d','-w','--no-show-raw-insn',exe]),report.parameters.length,img.verified);
  validate(stackAudit.kernelPeakBytes<=report.kernelFrameBytes,'Stack replay exceeds the predicted bound.');
  const stack={alignmentPaddingMax:15,argumentAndOutputBuffer:96,callReturnAddress:8,kernel:report.kernelFrameBytes};
  const memory={heapBytes:0,stackBytesMax:Object.values(stack).reduce((a,b)=>a+b,0),stack,
   imageBytes:img.imageBytes,pageBytes:4096,excludes:['OS and initial argv/environment','kernel I/O buffers','signals and external faults']};
  for(const [k,x] of [['maxStackBytes',memory.stackBytesMax],['maxImageBytes',memory.imageBytes]]){
   if(Object.hasOwn(options,k)&&(!Number.isSafeInteger(options[k])||x>options[k]))fail('MemoryBudgetError',k+' requires at least '+x+' bytes.');
  }
  if(bytes){
   validate(img.verified?.hex===bytes.toString('hex'),'Linked bytes do not match the kernel.');
   const bin=path.join(d,'kernel.bin'),file=path.join(d,'input.rap');
   fs.writeFileSync(file,original);
   command('objcopy',['-O','binary','--only-section=.verified',exe,bin]);
   validate(fs.readFileSync(bin).equals(bytes),'Independent extraction failed.');
   command('python3',[path.join(__dirname,'bridge.py'),file,bin]);
  }else validate(img.verified===null,'Unexpected formal section.');
  const receipt={schema:'raptor.certified.v1',target:'Linux x86-64',source:digest(Buffer.from(src)),executable:digest(buf),
   profile:options,proof:bytes?{kind:'Lean + Coq',scope:'Canonical source through .verified leaf. SysV input and valid caller return state assumed.',section:img.verified,
    lean:digest(fs.readFileSync(path.join(__dirname,'../proof/Kernel.lean'))),coq:digest(fs.readFileSync(path.join(__dirname,'../proof/Kernel.v')))}:
    {kind:'Compiler-checked',scope:'Interval, liveness and stack analysis. No machine-code theorem.'},
   memory,stackAudit,entry:check.name,parameters:report.parameters,outputs:report.output,
   slots:check.storage??null,vectors:check.vectors??null,checks:check.proofs,loads:img.loads};
  const json=JSON.stringify(receipt,null,2)+'\n';
  if(verify)validate(fs.readFileSync(certPath,'utf8')===json,'Receipt does not match the recomputed facts.');
  else{
   fs.writeFileSync(side,json);
   fs.linkSync(side,certPath);
   try{fs.linkSync(exe,dest)}catch(err){fs.unlinkSync(certPath);throw err}
  }
  return receipt;
 }finally{fs.rmSync(d,{force:true,recursive:true})}
}
module.exports={artifact,kernel,image,gen};
