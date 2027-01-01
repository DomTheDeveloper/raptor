/* Unit-cost byte edit distance. The compiler checks the row recurrence and
   both input bounds before emitting this call. No cached rows or strings. */
typedef unsigned long Word;
typedef unsigned char Byte;

long rt_distance(const Byte *s, long n, const Byte *t, long m) {
    while (n && m && *s==*t) { ++s; ++t; --n; --m; }
    while (n && m && s[n-1]==t[m-1]) { --n; --m; }
    if (!n || !m) return n + m;

    /* Transpose only if it saves block iterations. */
    if ((m+63)/64*n > (n+63)/64*m) {
        const Byte *tmp=s; s=t; t=tmp;
        long a=n; n=m; m=a;
    }

    /* At the left edge of each 64-byte strip the incoming difference
       D(i+1,j)-D(i,j) belongs to {-1,0,1}. The first strip has j=0,
       so that difference is always +1. A Myers bit-vector update
       computes both the new horizontal differences (pos,neg) and the
       next right edge. Unsigned overflow drops only carries beyond
       the strip. Consume the real top bit of each partial strip. */
    signed char edge[n];
    Word mask[256];
    long score = m;
    for (long j=0; j<m; j+=64) {
        long width = m-j<64 ? m-j : 64;
        for (int c=0; c<256; ++c) mask[c]=0;
        for (long k=0; k<width; ++k) mask[t[j+k]] |= 1ul << k;
        Word pos=~0ul, neg=0;
        for (long i=0; i<n; ++i) {
            int in = j ? edge[i] : 1;
            Word eq=mask[s[i]], xv=eq|neg, seed=eq|(Word)(in<0);
            Word xh=(((pos&seed)+pos)^pos)|seed;
            Word ph=neg|~(xh|pos), mh=pos&xh;
            int out=(int)((ph>>(width-1))&1)-(int)((mh>>(width-1))&1);
            edge[i]=(signed char)out;
            ph=(ph<<1)|(Word)(in>0);
            mh=(mh<<1)|(Word)(in<0);
            pos=mh|~(ph|xv);
            neg=ph&xv;
        }
    }
    /* Sum D(i+1,m)-D(i,m) from D(0,m)=m. */
    for (long i=0; i<n; ++i) score+=edge[i];
    return score;
}

/* The recurrence uses a low-bit mask (modulo a power of two). Unsigned
   computations modulo 2^64 preserve all those low bits. Empty inputs
   perform no updates, so the caller leaves the original seed alone. */
long rt_affine_repeat(long seed, long first, unsigned long factor,
                      unsigned long mask, long bytes, long extra) {
    if (bytes<=0 || extra<=0) return first;
    Word a=1;
    for (; bytes; bytes>>=1) {
        if (bytes&1) a*=factor;
        factor*=factor;
    }
    Word value=(Word)first, b=value-a*(Word)seed;
    for (; extra; extra>>=1) {
        if (extra&1) value=value*a+b;
        b*=a+1; a*=a;
    }
    return (long)(value&mask);
}

/* For deterministic table insertions with write-only counters, equality
   of the table before and after a whole pass implies that the following
   pass takes the same branches and makes exactly the same increments.
   Reject extrapolation if a signed counter might overflow. */
void rt_capture(const long *table, const long *counts, long n, long m, long *snap) {
    for (long i=0;i<n;i++) snap[i]=table[i];
    for (long i=0;i<m;i++) snap[n+i]=counts[i];
}
int rt_extrapolate(const long *table, long *counts, long n, long m,
                   long *snap, long extra) {
    if (extra<=0) return 0;
    for (long i=0;i<n;i++) if (snap[i]!=table[i]) return 0;
    for (long i=0;i<m;i++) {
        __int128 now=counts[i], delta=now-snap[n+i];
        __int128 final=now+delta*extra;
        if (delta<0 || final>__LONG_MAX__) return 0;
        snap[n+i]=(long)final;
    }
    for (long i=0;i<m;i++) counts[i]=snap[n+i];
    return 1;
}
