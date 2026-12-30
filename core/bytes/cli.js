'use strict';
// The standalone CLI chooses a native scan or the verified truth table.
// All labels are internal. Ignore user-defined names in assembly generation.
module.exports=function select(b,features){
    const fn='raptor_scan';
    const flags=new Set(features);
    if(['avx512f','avx512bw','popcnt'].every(x=>flags.has(x))){
        const vector=require('./x86')(fn,b.report.classifier,b.params,flags.has('avx512vbmi'));
        if(vector)return {code:vector,kind:'avx512'};
    }
    // A byte sum uses the identity table. Otherwise enumerate the same
    // predicate that was checked by the typed reduction front end.
    const values=b.truth ? b.truth() : Array.from({length:256},(_,i)=>i);
    if(values.length!==256 || !values.every(x=>Number.isInteger(x)&&x>=0&&x<=255))
        throw Error('invalid scan values');
    return {kind:'table',code:`.intel_syntax noprefix
.section .rodata
.Lvalues: .byte ${values.join(',')}
.text
.globl raptor_scan
.type raptor_scan,@function
raptor_scan:
    xor eax,eax
    lea rcx,[rip+.Lvalues]
    test rsi,rsi
    jz .Ldone
.Lscan:
    movzx edx,byte ptr [rdi]
    movzx edx,byte ptr [rcx+rdx]
    add rax,rdx
    inc rdi
    dec rsi
    jnz .Lscan
.Ldone:
    ret
.size raptor_scan,.-raptor_scan
.section .note.GNU-stack,"",@progbits
`};
};
