'use strict';
// Linux x86-64 System V. Accept the same n <= UINT32_MAX contract as the
// portable backend. Mask both the final load and the final classification.
module.exports=function assembly(name,kind,params={},vbmi=false){
  const {lo,hi,start,k}=params, sum=kind==='sum', nib=kind==='nibble';
  if(!['sum','nibble','interval','fold'].includes(kind))return null;
  const table=nib&&vbmi&&params.lookup;
  const common='raptor_nibbles_'+(table?table.length:0);
  const label='.L'+name+'_';
  const code=['.intel_syntax noprefix','.text','.p2align 5','.globl '+name,
    '.type '+name+', @function',name+':',
    'mov rax, -1','test rdi,rdi','jz '+label+'exit','mov ecx,esi','cmp rcx,rsi','jne '+label+'exit',
    'xor eax,eax'];
  const push=(...lines)=>code.push(...lines);
  function broadcast(reg,v){push('mov ecx,'+v,'vpbroadcastb zmm'+reg+',ecx');}
  if(sum){
    push('vpxord zmm20,zmm20,zmm20');
    for(let j=0;j<4;j++)push('vmovdqa64 zmm'+(j+16)+',zmm20');
  }else if(nib){
    if(table){
      push('vmovdqu8 zmm20,[rip+'+label+'data]');
      if(table.length===128)push('vmovdqu8 zmm21,[rip+'+label+'data+64]');
    }else push('vbroadcasti32x4 zmm20,[rip+'+label+'lo]','vbroadcasti32x4 zmm21,[rip+'+label+'hi]');
    // Fold identical loops, including separate incremental objects.
    push('jmp '+common,label+'exit:','ret', '.size '+name+',.-'+name,'.section .rodata');
    if(table)push('.p2align 6',label+'data: .byte '+table);
    else push('.p2align 4',label+'lo: .byte '+lo,label+'hi: .byte '+hi);
    push('.ifndef '+common,
         '.section .text.'+common+',"axG",@progbits,'+common+',comdat',
         '.hidden '+common,'.globl '+common,'.p2align 5',common+':');
    if(!table)broadcast(22,15);
  }else{
    broadcast(20,start);
    if(k!==1)broadcast(21,k);
    if(kind==='fold')broadcast(22,32);
  }
  function step(j,tail=false){
    const v='zmm'+j,t='zmm'+(j+8),mask='k'+(j+1),r=['r8','r9','r10','r11'][j];
    push('vmovdqu8 '+v+(tail?'{k6}{z}':'')+',[rdi+'+64*j+']');
    if(sum){
      const acc='zmm'+(16+(j%4));
      push('vpsadbw '+t+','+v+',zmm20','vpaddq '+acc+','+acc+','+t);
      return;
    }
    if(table){
      if(table.length===64)push('vpermb '+t+','+v+',zmm20');
      else push('vmovdqa64 '+t+','+v,'vpermi2b '+t+',zmm20,zmm21');
      push('vpcmpeqb '+mask+','+t+','+v);
    }else if(nib){
      push('vpsrlw '+t+','+v+',4','vpandd '+v+','+v+',zmm22','vpandd '+t+','+t+',zmm22',
        'vpshufb '+v+',zmm20,'+v,'vpshufb '+t+',zmm21,'+t,'vptestmb '+mask+','+t+','+v);
    }else{
      if(kind==='fold')push('vpord '+v+','+v+',zmm22');
      if(k===1)push('vpcmpeqb '+mask+','+v+',zmm20');
      else if(start===128&&k===128)push('vpmovb2m '+mask+','+v);
      else if(start+k===256)push('vpcmpub '+mask+','+v+',zmm20,5');
      else{
        if(start)push('vpsubb '+v+','+v+',zmm20');
        push('vpcmpub '+mask+','+v+',zmm21,1');
      }
    }
    if(tail)push('kandq '+mask+','+mask+',k6');
    push('kmovq '+r+','+mask,'popcnt '+r+','+r,'add rax,'+r);
  }
  // Align long streams once. This avoids split cache-line loads in the hot loop.
  push('cmp rsi,1024','jb '+label+'bulk','mov rcx,rdi','neg rcx','and ecx,63','jz '+label+'bulk',
    'mov rdx,-1','shl rdx,cl','not rdx','kmovq k6,rdx');
  step(0,true);
  push('add rdi,rcx','sub rsi,rcx',label+'bulk:','cmp rsi,256','jb '+label+'small','.p2align 5',label+'loop:');
  for(let j=0;j<4;j++)step(j);
  push('add rdi,256','sub rsi,256','cmp rsi,256','jae '+label+'loop',
    label+'small:','cmp rsi,64','jb '+label+'tail');
  step(0);
  push('add rdi,64','sub rsi,64','jmp '+label+'small',label+'tail:',
    'test rsi,rsi','jz '+label+'finish','mov ecx,esi','mov rdx,-1','shl rdx,cl','not rdx','kmovq k6,rdx');
  step(0,true);
  push(label+'finish:');
  if(sum)push('vpaddq zmm16,zmm16,zmm17','vpaddq zmm18,zmm18,zmm19','vpaddq zmm0,zmm16,zmm18',
    'vextracti64x4 ymm1,zmm0,1','vpaddq ymm0,ymm1,ymm0','vextracti128 xmm1,ymm0,1',
    'vpaddq xmm0,xmm1,xmm0','vpsrldq xmm1,xmm0,8','vpaddq xmm0,xmm1,xmm0','vmovq rax,xmm0');
  push('vzeroupper');if(!nib)push(label+'exit:');push('ret');
  if(nib)push('.endif');else push('.size '+name+',.-'+name);
  push('.section .note.GNU-stack,"",@progbits','');
  return code.join('\n');
};
