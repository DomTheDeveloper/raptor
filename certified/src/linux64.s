# Linux x86-64, GNU as. Prepend .equ RAPTOR_ARITY, n for n in [0,8].
# The kernel takes a pointer to n signed qwords and returns value in rax
# and status in rdx. All data storage except read-only strings is on stack.
.if (RAPTOR_ARITY < 0) || (RAPTOR_ARITY > 8)
.error "RAPTOR_ARITY must be 0..8"
.endif
.section .rodata
.Lrt_arity:     .ascii "ArityError\n"
.Lrt_arity_end:
.Lrt_format:    .ascii "NumberFormatError\n"
.Lrt_format_end:
.Lrt_range:     .ascii "InputRangeError\n"
.Lrt_range_end:
.Lrt_invalid:   .ascii "InvalidError\n"
.Lrt_invalid_end:

.section .text
.globl _start
.type _start,@function
_start:
    cmpq $(RAPTOR_ARITY+1), (%rsp)
    jne .Lrt_bad_arity
    leaq 16(%rsp), %r12               # argv[1] through argv[n]
    andq $-16, %rsp
    subq $96, %rsp                    # 8 qwords and 32 bytes for output
    xorl %r13d, %r13d
    movabsq $922337203685477580, %r14 # floor(2^63 / 10)
.Lrt_arg:
    cmpq $RAPTOR_ARITY, %r13
    je .Lrt_call
    movq (%r12,%r13,8), %rsi
    xorl %r8d, %r8d                   # negative sign
    xorl %r9d, %r9d                   # deferred range error
    movl $7, %r15d                    # max final digit for +2^63-1
    cmpb $45, (%rsi)
    jne .Lrt_check_plus
    incl %r8d
    incl %r15d                        # allow magnitude 2^63 for negatives
    jmp .Lrt_sign
.Lrt_check_plus:
    cmpb $43, (%rsi)
    jne .Lrt_first
.Lrt_sign:
    incq %rsi
.Lrt_first:
    xorl %eax, %eax
.Lrt_digit:
    movzbl (%rsi), %r10d
    subl $48, %r10d
    cmpl $9, %r10d
    ja .Lrt_bad_format                # also rejects an empty digit sequence
    cmpq %r14, %rax
    ja .Lrt_too_large
    jb .Lrt_accumulate
    cmpl %r15d, %r10d
    ja .Lrt_too_large
.Lrt_accumulate:
    leaq (%rax,%rax,4), %rax
    leaq (%r10,%rax,2), %rax
    jmp .Lrt_next
.Lrt_too_large:
    movl $1, %r9d                     # continue validating the entire token
.Lrt_next:
    incq %rsi
    cmpb $0, (%rsi)
    jne .Lrt_digit
    testl %r9d, %r9d
    jne .Lrt_bad_range
    testl %r8d, %r8d
    je .Lrt_store
    negq %rax                         # two's complement, including INT64_MIN
.Lrt_store:
    movq %rax, (%rsp,%r13,8)
    incq %r13
    jmp .Lrt_arg

.Lrt_call:
    movq %rsp, %rdi
    call raptor_kernel
    testq %rdx, %rdx
    jne .Lrt_bad_contract
    leaq 95(%rsp), %rsi
    movb $10, (%rsi)
    movq %rax, %r8
    testq %rax, %rax
    jns .Lrt_magnitude
    negq %rax                         # use unsigned division for magnitude
.Lrt_magnitude:
    movl $10, %ecx
.Lrt_output_digit:
    xorl %edx, %edx
    divq %rcx
    addb $48, %dl
    decq %rsi
    movb %dl, (%rsi)
    testq %rax, %rax
    jne .Lrt_output_digit
    testq %r8, %r8
    jns .Lrt_success
    decq %rsi
    movb $45, (%rsi)
.Lrt_success:
    leaq 96(%rsp), %rdx
    subq %rsi, %rdx
    xorl %ebx, %ebx
    movl $1, %edi                     # stdout
    jmp .Lrt_write

.Lrt_bad_arity:
    leaq .Lrt_arity(%rip), %rsi
    movl $(.Lrt_arity_end-.Lrt_arity), %edx
    jmp .Lrt_error
.Lrt_bad_format:
    leaq .Lrt_format(%rip), %rsi
    movl $(.Lrt_format_end-.Lrt_format), %edx
    jmp .Lrt_error
.Lrt_bad_range:
    leaq .Lrt_range(%rip), %rsi
    movl $(.Lrt_range_end-.Lrt_range), %edx
    jmp .Lrt_error
.Lrt_bad_contract:
    leaq .Lrt_invalid(%rip), %rsi
    movl $(.Lrt_invalid_end-.Lrt_invalid), %edx
.Lrt_error:
    movl $1, %ebx
    movl $2, %edi                     # stderr
.Lrt_write:
    movl $1, %eax                     # write(fd, cursor, remaining)
    syscall
    cmpq $-4, %rax                    # interrupted before writing
    je .Lrt_write
    testq %rax, %rax
    jle .Lrt_write_failed
    addq %rax, %rsi
    subq %rax, %rdx
    jne .Lrt_write
    jmp .Lrt_exit
.Lrt_write_failed:
    movl $1, %ebx
.Lrt_exit:
    movl %ebx, %edi
    movl $60, %eax                    # exit(status)
    syscall
.size _start, .-_start
.section .note.GNU-stack,"",@progbits
.text
