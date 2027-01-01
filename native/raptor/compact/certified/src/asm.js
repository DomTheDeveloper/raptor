'use strict';
// Linux x86-64 static scalar backend. Admission uses the same independent
// intermediate-range and loop analysis as the freestanding C backend.
const fs=require('node:fs'),path=require('node:path');
const R=require('./engine.js'),checked=require('./static.js');
const reject=(code,message,line=0)=>({ok:false,code,line,message});
const runtime=fs.readFileSync(path.join(__dirname,'linux64.s'),'utf8');
const min=-(1n<<63n),max=(1n<<63n)-1n,base=1n<<64n;
function asm(source,bounds={}){
 try{
  const proof=checked(source,'raptor_static',{bounds});
  if(!proof.ok)return proof;
  const f=R.compile(source,{machine:false}).at(-1);
  const unsupported=x=>{throw reject('AsmSubset','Use emit-c for collections or unsupported operations.',x.line)};
  if(f.params.some(p=>p.type!=='int'))unsupported(f);
  if(f.params.length>8)throw reject('AsmSubset','The certified executable takes at most eight integers. Each field of a record input counts as one.',f.line);
  const lines=[],vars=new Map(),intervals=new Map(),magic=[];
  let slots=0,serial=0,temps=0,peak=0;
  const label=()=>'.Lrt_body_'+serial++;
  const op=s=>lines.push('    '+s);
  const imm=(n,r='%rax')=>op('movabsq $'+n+', '+r);
  const address=name=>{if(!vars.has(name))throw Error('Missing binding');return vars.get(name)};
  f.params.forEach((p,i)=>{
   const facts=proof.report.parameters[i],lo=BigInt(facts.lo),hi=BigInt(facts.hi);
   const cell=(8*i)+'(%rdi)';vars.set(p.name,cell);
   intervals.set(p.name,[lo,hi]);
   op('movq '+cell+', %rax');
   if(lo>min){imm(lo,'%rcx');op('cmpq %rcx, %rax');op('jl .Lrt_fail')}
   if(hi<max){imm(hi,'%rcx');op('cmpq %rcx, %rax');op('jg .Lrt_fail')}
   if(facts.nonzero&&lo<=0n&&hi>=0n){op('testq %rax, %rax');op('je .Lrt_fail')}
  });
  // Conservative bounds for the optional reciprocal-multiply rule. Arguments
  // are read-only. Locals use the separately checked static path instead.
  function span(e){
   if(e.k==='num')return [e.v,e.v];
   if(e.k==='name')return intervals.get(e.name);
   if(e.k==='binary'&&['+','-'].includes(e.op)){
    const a=span(e.a),b=span(e.b);
    if(a&&b)return e.op==='+'?[a[0]+b[0],a[1]+b[1]]:[a[0]-b[1],a[1]-b[0]];
   }
  }
  function division(e){
   const d=e.b.v,r=span(e.a);
   if(!r||r[0]<0n||r[1]>max||d<1n)return false;
   if(d===1n){expr(e.a);return true}
   // Let m = ceil(B/d), B = 2^64. If hi*(m*d-B) < B then the
   // bias n*(m*d-B)/(B*d) is < 1/d. No floor can change.
   const m=(base+d-1n)/d;
   if(r[1]*(m*d-base)>=base)return false;
   magic.push({line:e.line,divisor:String(d),maxDividend:String(r[1]),multiplier:String(m)});
   expr(e.a);imm(m,'%rcx');op('mulq %rcx');op('movq %rdx, %rax');
   return true;
  }
  function expr(e){
   if(e.k==='num'){imm(e.v);return}
   if(e.k==='name'){op('movq '+address(e.name)+', %rax');return}
   if(e.k==='binary'&&e.op==='/'&&e.b.k==='num'&&division(e))return;
   if(e.k==='logic'){
    const end=label();
    expr(e.a);op('testq %rax, %rax');op((e.op==='and'?'je ':'jne ')+end);expr(e.b);lines.push(end+':');return;
   }
   const kind=e.k==='call'?e.name:e.op;
   const [a,b]=e.k==='call'?e.args:[e.a,e.b];
   if(!a||!b)unsupported(e);
   expr(a);op('pushq %rax');peak=Math.max(peak,++temps);
   expr(b);op('movq %rax, %rcx');op('popq %rax');temps--;
   const code={'+':'addq','-':'subq','*':'imulq'}[kind];
   if(code){op(code+' %rcx, %rax');return}
   if(kind==='/'||kind==='%'){
    op('cqto');op('idivq %rcx');if(kind==='%')op('movq %rdx, %rax');return;
   }
   op('cmpq %rcx, %rax');
   if(kind==='min'||kind==='max'){op((kind==='min'?'cmovg':'cmovl')+' %rcx, %rax');return}
   const c={'<':'l','<=':'le','>':'g','>=':'ge','==':'e','!=':'ne'}[kind];
   if(!c)unsupported(e);
   op('set'+c+' %al');op('movzbq %al, %rax');
  }
  function block(stmts){
   const local=[];
   for(const s of stmts){
    if(s.k==='for'){
     if(s.from||s.count<1)unsupported(s);
     const begin=label(),end=label(),place='-'+(8*++slots)+'(%rbp)';
     const last=s.start+BigInt(s.count)-1n;
     if(last>max||s.start<min)unsupported(s);
     vars.set(s.name,place);imm(s.start,'%rax');op('movq %rax, '+place);
     lines.push(begin+':');block(s.body);
     imm(last,'%rcx');op('cmpq %rcx, '+place);op('je '+end);
     op('incq '+place);op('jmp '+begin);lines.push(end+':');vars.delete(s.name);
    }else if(s.k==='if'||s.k==='while'){
     const begin=label(),other=label(),end=label();
     lines.push(begin+':');expr(s.e);op('testq %rax, %rax');op('je '+other);
     if(s.k==='if'){block(s.yes);op('jmp '+end);lines.push(other+':');block(s.no);lines.push(end+':')}
     else{block(s.body);op('jmp '+begin);lines.push(other+':')}
    }else if(s.k==='return'){
     expr(s.e);op('xorl %edx, %edx');op('leave');op('ret');
    }else if(['var','let','set'].includes(s.k)){
     expr(s.e);
     if(s.k!=='set'){local.push(s.name);vars.set(s.name,'-'+(8*++slots)+'(%rbp)')}
     op('movq %rax, '+address(s.name));
    }else unsupported(s);
   }
   for(const n of local)vars.delete(n);
  }
  block(f.body);
  const pro=['.equ RAPTOR_ARITY, '+f.params.length,runtime,'.text','.type raptor_kernel, @function','raptor_kernel:',
   '    pushq %rbp','    movq %rsp, %rbp','    subq $'+(8*slots)+', %rsp'];
  lines.push('.Lrt_fail:','    movl $1, %edx','    leave','    ret','.size raptor_kernel, .-raptor_kernel','.section .note.GNU-stack,"",@progbits','');
  return {ok:true,code:[...pro,...lines].join('\n'),report:{...proof.report,abi:'x86-64 Linux scalar',kernelFrameBytes:8*(slots+peak+1),reciprocals:magic}};
 }catch(e){if(e?.ok===false)return e;throw e}
}
module.exports=asm;
