'use strict';
// Replay the restricted emitter's stack protocol on the linked disassembly.
// Assumes trusted binutils. This is not an analyzer for arbitrary ELF files.
module.exports=function replay(disassembly,arity,verified){
 const requireFact=(p,msg)=>{if(!p)throw Object.assign(new Error(msg),{code:'StackProofError'})};
 const ops=[],index=new Map();
 for(const line of disassembly.split('\n')){
  const m=/^\s*([0-9a-f]+):\s+([a-z0-9]+)\s*(.*)$/.exec(line);
  if(!m)continue;
  const pc=parseInt(m[1],16),arg=m[3].split('#')[0].trim();
  index.set(pc,ops.length);ops.push({pc,k:m[2],arg});
 }
 const calls=ops.filter(x=>x.k==='call');
 requireFact(calls.length===1,'Expected just the application entry call.');
 const first=index.get(parseInt(calls[0].arg,16));
 requireFact(Number.isInteger(first)&&first>0,'Expected a direct entry call.');
 const pre=ops.slice(0,first);
 const changes=pre.filter(x=>/(?:,|^)%rsp$/.test(x.arg));
 requireFact(changes.length===2&&changes[0].k==='and'&&changes[0].arg==='$0xfffffffffffffff0,%rsp'&&
    changes[1].k==='sub'&&changes[1].arg==='$0x60,%rsp'&&
    !pre.some(x=>['push','pop','leave','ret','enter'].includes(x.k)),'Unexpected stack use in the command-line adapter.');
 const seen=new Map(),work=[[first,0,null]];
 let peak=0,edges=0,returns=0,backEdges=0;
 function schedule(i,bytes,frame,from){
  requireFact(i>=first&&i<ops.length,'A jump left the generated kernel.');
  if(i<=from)backEdges++;
  edges++;work.push([i,bytes,frame]);
 }
 while(work.length){
  let [i,used,frame]=work.pop();
  if(seen.has(i)){
   requireFact(seen.get(i)===used+'/'+frame,'A control-flow edge changes the stack shape at a join.');
   continue;
  }
  seen.set(i,used+'/'+frame);
  const {k,arg}=ops[i];
  if(k==='push'){
   requireFact((arg==='%rax'&&frame!==null)||(i===first&&arg==='%rbp'),'Unexpected stack push.');
   used+=8;
  }else if(k==='pop'){
   requireFact(arg==='%rax'&&frame!==null&&used>=frame+8,'Unmatched temporary pop.');
   used-=8;
  }else if(k==='mov'&&arg==='%rsp,%rbp'){
   requireFact(i===first+1&&used===8,'Unexpected frame pointer setup.');
  }else if(k==='sub'&&/^\$0x[0-9a-f]+,%rsp$/.test(arg)){
   requireFact(i===first+2&&used===8&&frame===null,'Unexpected stack allocation.');
   frame=used+parseInt(arg.slice(1),16);used=frame;
  }else if(k==='leave'){
   requireFact(frame!==null&&frame===used,'Unbalanced local storage at function exit.');
   used=0;frame=null;
  }else if(k==='ret'){
   requireFact(used===0&&frame===null,'A return would pop the wrong address.');returns++;continue;
  }else if(k.startsWith('j')){
   const to=index.get(parseInt(arg,16));
   schedule(to,used,frame,i);
   if(k==='jmp')continue;
  }else{
   requireFact(/^(mov|movabs|movzbq|cmp|test|xor|add|sub|imul|mul|cqto|idiv|incq?|cmovg|cmovl|set(l|g|le|ge|e|ne))$/.test(k),'Unrecognized kernel opcode '+k+'.');
   requireFact(!/(^|,)%[er]?(sp|bp)$/.test(arg)&&!arg.includes('%rsp'),'Unexpected frame access.');
   if(arg.includes('(')){
    const slot=/-(0x[0-9a-f]+)\(%rbp\)/.exec(arg),param=/^(0x[0-9a-f]+)?\(%rdi\),%(rax|rdi)$/.exec(arg);
    if(slot){
     const off=Number(slot[1]);requireFact(frame!==null&&off>=8&&off%8===0&&off<=frame-8,'Out-of-frame local.');
    }else{
     requireFact(param&&k==='mov'&&Number(param[1]||0)%8===0&&Number(param[1]||0)<arity*8,'Unexpected memory access in kernel.');
    }
   }
  }
  peak=Math.max(peak,used);
  schedule(i+1,used,frame,i);
 }
 requireFact(returns>0&&(!verified||seen.has(index.get(verified.address))),'No reachable return or missing verified section.');
 return {kernelPeakBytes:peak,instructions:seen.size,edges,backEdges,returns};
};
