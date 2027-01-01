// The image linker owns these two regions. No runtime code generation.
.text
.p2align 5
.globl BODY
.type BODY,@function
BODY:
.fill 448,1,0xcc
.size BODY,.-BODY
.section .rodata
.p2align 3
.globl raptor_schedule
.type raptor_schedule,@object
raptor_schedule:
.fill 336,1,0xa7
.size raptor_schedule,.-raptor_schedule
.section .note.GNU-stack,"",@progbits
