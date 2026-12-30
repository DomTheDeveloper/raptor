// Linux x86-64 SysV, LP64. No initialization, writable globals or TLS.
// The kernel supplies argc, argv and a terminated string per argument.
// Align before calling C++ and exit with its status. No dynamic loader.
#include <stdint.h>
#include <stddef.h>
#ifndef RAPTOR_LENGTH_TEST
__asm__(".text\n.globl _start\n.type _start,@function\n_start:\n"
        "xor %ebp,%ebp\nmov (%rsp),%rdi\nlea 8(%rsp),%rsi\n"
        "and $-16,%rsp\ncall raptor_main\nmov %eax,%edi\n"
        "mov $60,%eax\nsyscall\nud2\n.size _start,.-_start\n");

#endif

static bool send_bytes(long fd, const char *p, size_t remaining) {
    while (remaining) {
        long done;
        __asm__ volatile("syscall" : "=a"(done)
                         : "a"(1L), "D"(fd), "S"(p), "d"(remaining)
                         : "rcx", "r11", "cc", "memory");
        if (done == -4) continue; // EINTR
        if (done <= 0) return false;
        p += done;
        remaining -= size_t(done);
    }
    return true;
}

template<size_t N> static int error(const char (&message)[N]) {
    char line[N];
    for (size_t i = 0; i < N - 1; ++i) line[i] = message[i];
    line[N - 1] = '\n';
    send_bytes(2, line, N);
    return 1;
}

static inline size_t byte_length(const char *p) {
    size_t n = 0;
#if defined(__AVX2__)
    // Linux process-entry strings reside in normal readable stack pages.
    // Peel the prefix to keep each assembly load within ONE mapped page.
    // The last comparison may include padding beyond NUL, as in a vector
    // strlen. Only its first match is used. There is no C++ vector lvalue.
    while (uintptr_t(p+n) & 31u) {
        if (!p[n]) return n;
        ++n;
    }
    using Lanes = char __attribute__((vector_size(32)));
    const Lanes zero = {};
    for (;;) {
        unsigned stops;
        // Search aligned groups of four vectors. A 128-byte group never
        // crosses a Linux x86-64 page. An unsigned lane minimum is zero
        // exactly when one of its four input bytes is zero. On a hit,
        // inspect the vectors in address order to find the first NUL.
        if (!(uintptr_t(p+n) & 127u)) {
            for (;;) {
                __asm__ volatile("vmovdqa (%1), %%ymm1\n\t"
                        "vmovdqa 64(%1), %%ymm2\n\t"
                        "vpminub 32(%1), %%ymm1, %%ymm1\n\t"
                        "vpminub 96(%1), %%ymm2, %%ymm2\n\t"
                        "vpminub %%ymm2, %%ymm1, %%ymm1\n\t"
                        "vpcmpeqb %%ymm1, %2, %%ymm1\n\t"
                        "vpmovmskb %%ymm1, %0"
                        : "=r"(stops) : "r"(p+n), "x"(zero)
                        : "ymm1", "ymm2", "memory");
                if (stops) break;
                n += 128;
            }
        }
        __asm__ volatile("vpcmpeqb (%1), %2, %%ymm1\n\t"
                "vpmovmskb %%ymm1, %0"
                : "=r"(stops) : "r"(p+n), "x"(zero) : "ymm1", "memory");
        if (stops) return n + __builtin_ctz(stops);
        n += 32;
    }
#else
    while (p[n]) ++n;
    return n;
#endif
}

template<class UInt> static int decimal_line(UInt magnitude, bool negative) {
    // 39 digits for uint128, an optional sign and a newline.
    char buffer[41];
    char *end = buffer + sizeof(buffer), *p = end;
    *--p = '\n';
    do {
        *--p = char('0' + magnitude % 10);
        magnitude /= 10;
    } while (magnitude);
    if (negative) *--p = '-';
    return send_bytes(1, p, size_t(end - p)) ? 0 : error("WriteError");
}
