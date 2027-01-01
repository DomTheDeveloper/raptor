/* The n internal heap nodes occupy [0,n), with leaves at [n,2*n].
 * Leaf t in round r is A*t+B*r+C. A parent is (P*left+Q*right+K) % M.
 * All inputs are nonnegative, coeffs < M <= 2^31-1. The compiler has
 * verified that the original expressions cannot overflow a signed word. */
typedef unsigned long U;

/* Sum the arithmetic progression reduced modulo m. Small counts take a
 * simple addition per root. For larger counts subtract m times the number
 * of wraps, computed by transposing the lattice below the progression.
 * Unsigned cancellation is exact mod 2^64, and the result is below 2^62. */
static inline U progression(U n, U a, U b, U m) {
    if (a == 0) return n*b;
    if (n <= 128) {
        U result = 0;
        for (U i=0; i<n; ++i) {
            result += b;
            b += a;
            if (b >= m) b -= m;
        }
        return result;
    }
    U raw = n*b + n*(n-1)/2*a, scale = m, wraps = 0;
    for (;;) {
        if (a >= m) { wraps += n*(n-1)/2*(a/m); a %= m; }
        if (b >= m) { wraps += n*(b/m); b %= m; }
        U h = a*n+b;
        if (h < m) return raw - scale*wraps;
        n = h/m;
        b = h%m;
        U tmp = m; m = a; a = tmp;
    }
}

long rt_tree(long n, long rounds, long modulus, long p, long q, long k,
             long a, long b, long c, long initial) {
    U leaves = (U)n+1, m = (U)modulus;
    U P = (U)p, Q = (U)q, K = (U)k, A = (U)a, B = (U)b, C = (U)c;
    U s = (P+Q)%m;
    /* At width w, mass is the sum of path coefficients and moment is
     * their index-weighted sum. Track the same two quantities for the
     * first leaves % w entries, extending that count one bit at a time.
     * Each new right half shifts indices by w. */
    U w = 1, mass = 1%m, moment = 0, prefix = 0, first = 0, bias = 0;
    while (2*w <= leaves) {
        if (leaves & w) {
            first = (P*moment + Q*(first + (w*prefix)%m))%m;
            prefix = (P*mass + Q*prefix)%m;
        } else {
            first = P*first%m;
            prefix = P*prefix%m;
        }
        moment = (s*moment + Q*(w*mass%m))%m;
        mass = s*mass%m;
        bias = (s*bias + K)%m;
        w *= 2;
    }
    /* The first h entries are parents with left leaf w-h+2*t. The rest
     * are leaves t-h. No expression sums more than three 31-bit products. */
    U h = leaves-w, suffix = (mass+m-prefix)%m;
    U tail = (moment+2*m-first-h*suffix%m)%m;
    U base = (s*((A*(w-h))%m+C)%m + Q*A + K)%m;
    U root = (bias + base*prefix%m + 2*(s*A%m)*first%m + A*tail%m + C*suffix%m)%m;
    U delta = B*(s*prefix%m+suffix)%m;
    return (long)((U)initial + progression((U)rounds,delta,root,m));
}
