// Linux x86-64. From the repository root, run with both -mavx2 and -mno-avx2.
// g++ -std=c++17 -O3 -mavx2 tests/linux_cli_length.cpp -o /tmp/length && /tmp/length
#define RAPTOR_LENGTH_TEST
#include "../certified/src/linux_cli.h"
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

int main() {
    const long page = sysconf(_SC_PAGESIZE);
    if (page <= 0 || page % 128) return 2;
    const size_t bytes = 32 * size_t(page);
    const size_t total = bytes + 2 * size_t(page);
    char *map = static_cast<char *>(mmap(nullptr, total, PROT_NONE,
                                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0));
    if (map == MAP_FAILED) return 2;
    char *data = map + page;
    if (mprotect(data, bytes, PROT_READ | PROT_WRITE)) return 2;
    for (size_t i = 0; i < bytes; ++i) data[i] = char(1 + i % 255);

    size_t checks = 0;
    auto check = [&](size_t start, size_t n) {
        const size_t got = byte_length(data + start);
        if (got != n) {
            fprintf(stderr, "offset %zu, expected %zu, got %zu\n", start, n, got);
            return false;
        }
        ++checks;
        return true;
    };
    // Include a later NUL at lane zero. Using ctz on the combined mask
    // instead of checking vectors in order would return the wrong index.
    for (size_t start = 0; start < 128; ++start) {
        for (size_t n = 0; n < 512; ++n) {
            const size_t first = start + n, next = (first | size_t(31)) + 1;
            const char a = data[first], b = data[next];
            data[first] = data[next] = 0;
            if (!check(start, n)) return 1;
            data[first] = a;
            data[next] = b;
        }
    }
    // Place the only NUL against the upper guard. Exercise every length
    // through one page and starts near the 30-page and 32-page sizes.
    data[bytes - 1] = 0;
    for (size_t n = 0; n <= size_t(page); ++n)
        if (!check(bytes - 1 - n, n)) return 1;
    for (size_t i = 0; i < 512; ++i) {
        if (!check(i, bytes - 1 - i)) return 1;
        const size_t n = 30 * size_t(page) - 256 + i;
        if (!check(bytes - 1 - n, n)) return 1;
    }
    if (munmap(map, total)) return 2;
    printf("argument length passed %zu guarded cases\n", checks);
}
