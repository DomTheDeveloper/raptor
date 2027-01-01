#pragma once
/* Direct SysV AMD64 emission for complete reductions and literal output.
 * The normal source pass runs first. Reuse its AST matchers, give the same
 * argument and error behavior, and decline any less specific shape. */
static bool directStub(const F& f, string& out) {
    string body, data, matched;
    if(product(f)){
        body="movq 8(%rsi),%rdi\njmp rt_fact\n";
    }else if(pipeline(f,matched)){
        // The matcher has resolved compose, filter, map, and the terminal
        // sum. Extract only the two numeric immediates from those ASTs.
        auto power=lookup(f.body[1].x.a[1].op);
        auto fold=lookup(f.body[2].x.a[0].op);
        if(!power||!fold)return false;
        const auto& mapExpr=fold->body[0].x.a[0].a[0];
        const auto& filter=mapExpr.a[0].a[0];
        long threshold;
        if(!number(filter.a[1].a[1].a[1],threshold))return false;
        auto& term=power->body[0].x;
        int degree=term.op=="*"?2:term.op=="1"?0:1;
        if(matched!="return rt_fold(argv[1],argv[2],"+lit(threshold)+","+to_string(degree)+");")return false;
        body="movq 8(%rsi),%rdi\nmovq 16(%rsi),%rsi\nmovabsq $"+to_string(threshold)+
             ",%rdx\nmovl $"+to_string(degree)+",%ecx\njmp rt_fold\n";
    }else if(f.params.empty()&&f.body.size()==1&&f.body[0].k=="expr"&&
             callof(f.body[0].x,"print",1)){
        const auto& value=f.body[0].x.a[1];
        const auto& s=value.op;
        if(!value.a.empty()||s.size()<2||s.front()!='"'||s.back()!='"'||
           s.find('\\')!=string::npos)return false;
        // Literal bytes never become assembler tokens, even embedded
        // punctuation. Keep a terminator so the empty literal has storage.
        data=".section .rodata,\"a\",@progbits\n.Lliteral:\n";
        for(size_t i=1;i+1<s.size();++i)
            data+=".byte "+to_string((unsigned char)s[i])+"\n";
        data+=".byte 0\n";
        body="leaq .Lliteral(%rip),%rdi\nmovabsq $"+to_string(s.size()-2)+",%rsi\njmp rt_line\n";
    }else if(triangle(f,matched)){
        auto t=typeOf(f.params[0].type);
        if(t.base!="int"||!t.dims.empty()||t.lo<0||t.hi>100000)return false;
        // One stack slot aligns the call and receives the parsed integer.
        body=R"asm(pushq %rax
movq 8(%rsi),%rdi
movq %rsp,%rsi
call rt_parse
popq %rcx
testl %eax,%eax
jnz .Lparse
)asm";
        // Unsigned upper bound rejects negative values as well.
        body+="cmpq $"+to_string(t.hi)+",%rcx\nja .Linvalid\n";
        if(t.lo)body+="cmpq $"+to_string(t.lo)+",%rcx\njb .Linvalid\n";
        // q=n^2 fits one word. q*(q-1) is divisible by 12, but can
        // require a second word. Shift the full product by two before
        // multiplying by the inverse of 3 mod 2^64. The quotient is
        // nonnegative and at most (10^20-10^10)/12 < LONG_MAX.
        body+=R"asm(imulq %rcx,%rcx
leaq -1(%rcx),%rax
mulq %rcx
shrdq $2,%rdx,%rax
movabsq $0xaaaaaaaaaaaaaaab,%rdi
imulq %rax,%rdi
jmp rt_print
.Lparse:
movl %eax,%edi
jmp rt_error
.Linvalid:
movl $3,%edi
jmp rt_error
)asm";
    }else return false;
    out=".section .text.raptor_main,\"ax\",@progbits\n"
        ".globl raptor_main\n.type raptor_main,@function\nraptor_main:\n"
        "cmpq $"+to_string(f.params.size()+1)+",%rdi\njne .Larity\n"+body+
        ".Larity:\nmovl $1,%edi\njmp rt_error\n"
        ".size raptor_main,.-raptor_main\n"+data+
        ".section .note.GNU-stack,\"\",@progbits\n";
    return true;
}
