# Load 10^12 in base 1024, then issue orbit.sum with seed 42.
    addi a0, zero, 931
    slli a0, a0, 10
    addi a0, a0, 330
    slli a0, a0, 10
    addi a0, a0, 324
    slli a0, a0, 10
    addi a1, zero, 42
    .insn r 0x0b, 0, 0, zero, a0, a1
    .insn r 0x0b, 0, 0, a0, a0, a1
    addi a2, a0, 17
    addi a3, zero, -1
    .insn r 0x0b, 0, 0, a3, zero, a1
    ebreak
