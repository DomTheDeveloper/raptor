# Test build only. The linker places .meter on an extra page. The normal
# driver's first code address and all following executable bytes stay fixed.
.text
.globl _start
.type _start,@function
_start:
    call prime
    mov %rsp,%rdi
    call entry
    jmp finish
    nop
.size _start, .-_start

.section .meter,"ax",@progbits
prime:
    # RSP here is 8 below the initial SP. Leave this return slot untouched.
    movabs $0xf9bb75d24a8dc6e3,%rax
    mov $-16376,%rcx
1:  mov %rax,(%rsp,%rcx)
    add $8,%rcx
    jne 1b
    ret
finish:
    mov %eax,%r12d
    movabs $0xf9bb75d24a8dc6e3,%rax
    mov $-16384,%rcx
2:  cmp %rax,(%rsp,%rcx)
    jne 3f
    add $8,%rcx
    jne 2b
3:  neg %rcx
    mov %rcx,-8(%rsp)
    lea -8(%rsp),%rsi
    mov $8,%edx
    mov $2,%edi
    mov $1,%eax
    syscall
    mov %r12d,%edi
    mov $60,%eax
    syscall
    ud2
.section .note.GNU-stack,"",@progbits
