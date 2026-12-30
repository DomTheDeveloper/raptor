.text
.globl _start
.type _start,@function
_start:
    mov %rsp,%rdi
    call entry
    mov %eax,%edi
    mov $60,%eax
    syscall
    ud2
.size _start, .-_start
.section .note.GNU-stack,"",@progbits
