/* Small freestanding CLI support. No libc, heap or global scratch state. */
#include "rt.h"
typedef unsigned long U;
typedef unsigned __int128 W;

static int send(int fd, const char *s, U n) {
    while (n) {
        long sent;
        __asm__ volatile ("syscall" : "=a"(sent)
                          : "a"(1L), "D"((long)fd), "S"(s), "d"(n)
                          : "rcx", "r11", "cc", "memory");
        if (sent == -4) continue; /* EINTR */
        if (sent <= 0) return 1;
        s += sent;
        n -= (U)sent;
    }
    return 0;
}

int rt_error(int code) {
#define FAIL(msg) do { send(2, msg "\n", sizeof(msg)); return 1; } while (0)
    switch (code) {
        case 1: FAIL("ArityError");
        case 2: FAIL("NumberFormatError");
        case 3: FAIL("InvalidError");
        case 4: FAIL("CapacityError");
        case 6: FAIL("WriteError");
        default: FAIL("HostLimitError");
    }
#undef FAIL
}

long rt_len(const char *s) {
    U n = ~0UL;
    __asm__ volatile ("repne scasb" : "+D"(s), "+c"(n) : "a"(0) : "cc", "memory");
    return (long)(~n - 1);
}

/* Generated block operations can call these when GCC decides to outline. */
__attribute__((visibility("hidden")))
void *memset(void *dst, int c, U n) {
    void *p = dst;
    __asm__ volatile ("rep stosb" : "+D"(p), "+c"(n) : "a"(c) : "memory");
    return dst;
}
__attribute__((visibility("hidden")))
void *memcpy(void *dst, const void *src, U n) {
    void *p = dst;
    __asm__ volatile ("rep movsb" : "+D"(p), "+S"(src), "+c"(n) : : "memory");
    return dst;
}
__attribute__((visibility("hidden")))
void *memmove(void *dst, const void *src, U n) {
    if ((U)dst - (U)src >= n) return memcpy(dst, src, n);
    unsigned char *a = dst;
    const unsigned char *b = src;
    while (n) { --n; a[n] = b[n]; }
    return dst;
}

static inline int decimal(char c) { return (unsigned)(c - '0') < 10; }

int rt_parse(const char *s, long *out) {
    int negative = *s == '-';
    s += negative || *s == '+';
    if (!decimal(*s)) return 2;
    U x = 0;
    do {
        unsigned digit = (unsigned)(*s++ - '0');
        if (__builtin_expect(x > 922337203685477580UL, 0) ||
            __builtin_expect(x == 922337203685477580UL && digit > 7u + negative, 0)) {
            while (decimal(*s)) ++s;
            return *s ? 2 : 3;
        }
        x = x*10 + digit;
    } while (decimal(*s));
    if (*s) return 2;
    *out = (long)(negative ? 0UL - x : x);
    return 0;
}

static int emit(const char *p, U n) {
    return send(1, p, n) ? rt_error(6) : 0;
}
int rt_line(const char *s, long n) {
    char line[256];
    if ((U)n >= sizeof(line)) {
        if (n < 0) return rt_error(3);
        return emit(s, (U)n) || emit("\n", 1);
    }
    memcpy(line, s, (U)n);
    line[n] = '\n';
    return emit(line, (U)n + 1);
}
int rt_print(long x) {
    char b[24], *p = b + sizeof b;
    U y = x < 0 ? 0UL-(U)x : (U)x;
    *--p = '\n';
    do {
        *--p = (char)('0' + y % 10);
        y /= 10;
    } while (y);
    if (x < 0) *--p = '-';
    return emit(p, (U)(b + sizeof b - p));
}

/* Decimal products. Group consecutive factors into base 10^16 leaves,
 * multiply in a balanced tree and format the resulting limbs directly.
 * Limbs never exceed 10^16-1. With n <= 100000 each complete group has
 * at least three factors. A full column and its carry therefore fit in W. */
#define DBASE 10000000000000000UL
static inline W split16(W v, U *digit) {
    U q, r, high = (U)(v >> 64), extent = 0;
    if (__builtin_expect(high >= DBASE, 0)) {
        extent = high / DBASE;
        high %= DBASE;
    }
    __asm__("divq %4" : "=a"(q), "=d"(r) : "a"((U)v), "d"(high), "r"(DBASE) : "cc");
    *digit = r;
    return ((W)extent << 64) | q;
}

/* Split pairs of base 10000 values and then groups of base 100 digits
 * using exact reciprocal multiplies over the indicated finite ranges. */
static inline void print8(char *p, unsigned d) {
    U x = ((U)(d % 10000) << 32) | (d / 10000);
    U hi = (x * 5243 >> 19) & 0x7f0000007fUL;
    U y = hi | ((x - 100 * hi) << 16);
    U t = (y * 205 >> 11) & 0x000f000f000f000fUL;
    U a = 0x3030303030303030UL + t + ((y - 10*t) << 8);
    __builtin_memcpy(p, &a, 8);
}

static inline unsigned merge16(U *row, unsigned a, unsigned b, U *tmp) {
    const U *x = row, *y = row + a;
    if (a == 1 && b == 1) {
        U hi = (U)split16((W)*x * *y, row);
        if (hi) row[1] = hi;
        return 1 + !!hi;
    }
    W carry = 0;
    unsigned j = 0;
    /* Preserve only the left hand side, which is overwritten first. When
     * writing row[j] over y[j-a], that limb contributed last at j-1. */
    for (; j < a; ++j) tmp[j] = x[j];
    unsigned end = a + b - 1;
    for (j = 0; j < end; ++j) {
        unsigned lo = j < b ? 0 : j - b + 1;
        unsigned hi = j < a ? j : a - 1;
        W column = carry;
        for (unsigned k = lo; k <= hi; ++k)
            column += (W)tmp[k] * y[j-k];
        carry = split16(column, row+j);
    }
    if (carry) row[j++] = (U)carry;
    return j;
}

int rt_fact(const char *s) {
    long n;
    int err = rt_parse(s, &n);
    if (err) return rt_error(err == 3 && *s != '-' ? 5 : err);
    if (n < 0) return rt_error(3);
    if (n > 100000) return rt_error(5);
    unsigned top = (unsigned)n;
    unsigned capacity = top / 3 + 2;
    U limbs[capacity], scratch[capacity];
    unsigned length[capacity];
    unsigned count = 0, k = 2;
    do {
        U product = 1;
        if (top < 10000 && k + 3 <= top) {
            product = (U)(k*(k+1)) * ((k+2)*(k+3));
            k += 4;
        }
        while (k <= top) {
            U next;
            if (__builtin_mul_overflow(product, (U)k, &next) || next >= DBASE) break;
            product = next;
            ++k;
        }
        limbs[count] = product;
        length[count++] = 1;
    } while (k <= top);
    while (count > 1) {
        unsigned read = 0, write = 0;
        for (unsigned i = 0; i < count; i += 2) {
            unsigned a = length[i], b = i+1 < count ? length[i+1] : 0;
            unsigned size = b ? merge16(limbs + read, a, b, scratch) : a;
            length[i/2] = size;
            if (read != write)
                for (unsigned j = 0; j < size; ++j) limbs[write + j] = limbs[read + j];
            write += size;
            read += a + b;
        }
        count = (count + 1) / 2;
    }
    char buffer[16*length[0]+1], *p = buffer;
    for (unsigned j = length[0]; j; ) {
        U t = limbs[--j];
        print8(p, (unsigned)(t / 100000000));
        print8(p+8, (unsigned)(t % 100000000));
        p += 16;
    }
    *p++ = '\n';
    char *start = buffer;
    while (*start == '0') ++start;
    return emit(start, (U)(p-start));
}

/* Exact filtered moments. The cold path handles signed arguments longer than
 * a machine word and reductions which overflow while values are in range.
 * Linux x86-64 limits each CLI word to 131071 non-NUL bytes. For degrees
 * <= 2 there are fewer than 65536 summands of magnitude below
 * 4*10^(2*131071). Two product limbs and a sign are sufficient headroom. */
#define WORD_LIMIT 131071
#define NLIMB ((2 * WORD_LIMIT + 8)/9 + 2)
#define RADIX 1000000000U
#define COLD __attribute__((noinline,optimize("Os")))
typedef struct { unsigned n, neg, d[NLIMB]; } Decimal;

static COLD void integer(Decimal *r, long x) {
    r->neg = x < 0;
    U y = x < 0 ? 0UL - (U)x : (U)x;
    r->n = 0;
    while (y) { r->d[r->n++] = (unsigned)(y%RADIX); y /= RADIX; }
}
static COLD int read_token(Decimal *r, const char *a, const char *b) {
    if (a == b) return 2;
    r->neg = *a == '-';
    if (r->neg || *a == '+') ++a;
    if (a == b) return 2;
    while (a != b && *a == '0') ++a;
    r->n = 0;
    if (a == b) r->neg = 0;
    while (a != b) {
        const char *start = b-a < 9 ? a : b-9;
        unsigned x = 0;
        for (const char *s = start; s != b; ++s) {
            if (!decimal(*s)) return 2;
            x = x * 10 + (unsigned)(*s-'0');
        }
        r->d[r->n++] = x;
        b = start;
    }
    return 0;
}
static COLD int magnitude(const Decimal *x, const Decimal *y) {
    if (x->n != y->n) return x->n < y->n ? -1 : 1;
    for (unsigned i = x->n; i; ) {
        --i;
        if (x->d[i] != y->d[i]) return x->d[i] < y->d[i] ? -1 : 1;
    }
    return 0;
}
static COLD void normalize(Decimal *r, unsigned n, unsigned neg) {
    while (n && !r->d[n-1]) --n;
    r->n = n;
    r->neg = n && neg;
}
/* Addition permits in-place results, including r == x == y. */
static COLD void plus(Decimal *r, const Decimal *x, const Decimal *y) {
    if (magnitude(x,y) < 0) { const Decimal *t = x; x = y; y = t; }
    unsigned n = x->n, sign = x->neg, subtract = x->neg != y->neg;
    int carry = 0;
    for (unsigned i = 0; i < n; ++i) {
        int b = i < y->n ? (int)y->d[i] : 0;
        int v = (int)x->d[i] + (subtract ? -b : b) + carry;
        carry = (v >= (int)RADIX) - (v < 0);
        r->d[i] = (unsigned)(v - (int)RADIX * carry);
    }
    if (carry > 0) r->d[n++] = 1;
    normalize(r,n,sign);
}
/* Multiplication writes to a separate temporary. */
static COLD void times(Decimal *r, const Decimal *x, const Decimal *y) {
    unsigned n = x->n + y->n;
    if (!x->n || !y->n) { r->n = r->neg = 0; return; }
    memset(r->d, 0, n * sizeof(unsigned));
    for (unsigned i = 0; i < x->n; ++i) {
        U carry = 0;
        for (unsigned j = 0; j < y->n; ++j) {
            U v = (U)x->d[i]*y->d[j] + r->d[i+j] + carry;
            r->d[i+j] = (unsigned)(v%RADIX);
            carry = v/RADIX;
        }
        r->d[i+y->n] = (unsigned)carry;
    }
    normalize(r,n,x->neg != y->neg);
}
static COLD int write_decimal(const Decimal *x) {
    if (!x->n) return rt_print(0);
    char out[9*NLIMB+2], *p = out + sizeof out;
    *--p = '\n';
    for (unsigned i = 0; i < x->n; ++i) {
        unsigned v = x->d[i];
        for (unsigned j = 0; j < 9; ++j) {
            *--p = (char)('0' + v%10);
            v /= 10;
        }
    }
    while (*p == '0') ++p;
    if (x->neg) *--p = '-';
    return emit(p,(U)(out + sizeof out - p));
}
static COLD int exact_fold(const char *s, const char *off, long cutoff, int degree) {
    long n = rt_len(s), m = rt_len(off);
    if (n > WORD_LIMIT || m > WORD_LIMIT) return rt_error(5);
    if (n < 2 || *s != '[' || s[n-1] != ']') return rt_error(3);
    Decimal x, bound, sum, squares, tmp, z;
    integer(&bound,cutoff);
    integer(&sum,0);
    integer(&squares,0);
    long count = 0;
    if (n > 2) {
        const char *end = s + n - 1, *p = s + 1;
        for (;;) {
            const char *a = p;
            while (p != end && *p != ',') ++p;
            const char *b = p;
            while (a != b && *a == ' ') ++a;
            while (a != b && b[-1] == ' ') --b;
            if (read_token(&x,a,b)) return rt_error(2);
            int keep = x.neg != bound.neg ? !x.neg :
                       (x.neg ? magnitude(&x,&bound) < 0 : magnitude(&x,&bound) > 0);
            if (keep) {
                ++count;
                if (degree) plus(&sum,&sum,&x);
                if (degree == 2) {
                    times(&tmp,&x,&x);
                    plus(&squares,&squares,&tmp);
                }
            }
            if (p == end) break;
            ++p;
        }
    }
    if (read_token(&bound,off,off+m)) return rt_error(2);
    if (!degree || !count) return rt_print(count);
    /* Compute the shifted moment from the unshifted moments. The offset
     * may be very long, so avoid multiplying it once per element. */
    integer(&x,count);
    times(&tmp,&x,&bound);
    if (degree == 1) {
        plus(&sum,&sum,&tmp);
        return write_decimal(&sum);
    }
    plus(&sum,&sum,&sum);
    plus(&sum,&sum,&tmp);
    times(&z,&sum,&bound);
    plus(&squares,&squares,&z);
    return write_decimal(&squares);
}

int rt_fold(const char *s, const char *off, long cutoff, int degree) {
    if ((unsigned)degree > 2) return rt_error(3);
    long shift;
    if (*s != '[' || rt_parse(off,&shift)) goto retry;
    const char *p = s + 1;
    long total = 0;
    if (*p != ']') {
        for (;;) {
            while (*p == ' ') ++p;
            int neg = *p == '-';
            p += neg || *p == '+';
            if (!decimal(*p)) goto retry;
            long x = 0;
            do {
                if (__builtin_expect(x > 922337203685477579L, 0)) goto retry;
                x = x * 10 + (*p++ - '0');
            } while (decimal(*p));
            if (neg) x = -x;
            if (x > cutoff) {
                long term = 1;
                if (degree && __builtin_add_overflow(x,shift,&term)) goto retry;
                if (degree == 2 && __builtin_mul_overflow(term,term,&term)) goto retry;
                if (__builtin_add_overflow(total,term,&total)) goto retry;
            }
            while (*p == ' ') ++p;
            if (*p != ',') break;
            ++p;
        }
    }
    if (*p == ']' && !p[1]) return rt_print(total);
retry:
    return exact_fold(s,off,cutoff,degree);
}
