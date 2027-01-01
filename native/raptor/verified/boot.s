# Initial Linux stack has argc then argv. Kernel entry is 16-byte aligned.
.section .text.boot,"ax",@progbits
.globl _start
.type _start,@function
_start:
    xor %ebp,%ebp
    mov (%rsp),%rdi
    lea 8(%rsp),%rsi
    call raptor_main
    mov %eax,%edi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
