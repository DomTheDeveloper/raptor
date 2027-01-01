'use strict';
// Early entry for exact products of an integer interval, including recursive
// products already lowered to loops. Only the checked arithmetic data flow is
// used. Any other operation, additional contract or arithmetic policy rejects
// the transform. On a runtime miss the unchanged exact program starts normally.
const skip = Symbol('not an interval product');
function need(ok) { if (!ok) throw skip; }
function node(v,kind,fields) {
  need(v && v.k === kind);
  const allowed = fields.split(' ');
  for (const k of Object.keys(v))
    need(k === 'k' || k === 'line' || allowed.includes(k) || v[k] === undefined);
}
function name(e,x) { node(e,'name','name'); need(e.name === x); }
function literal(e,lo,hi) {
  node(e,'num','v');
  need(typeof e.v === 'bigint' && e.v >= lo && e.v <= hi);
  return e.v;
}
function op(e,code) { node(e,'binary','op a b'); need(e.op === code); }
function variable(s) {
  node(s,'var','type declaration name floor original inferred e');
  need(s.type === 'int' && (!s.declaration || s.declaration === 'int') &&
       (s.floor === undefined || s.floor === 0n));
}
function store(s,x) { node(s,'set','name e'); need(s.name === x); }
function decrement(e,x) { op(e,'-'); name(e.a,x); literal(e.b,1n,1n); }
function product(f) {
  need(f.mode === 'finite' && f.type === 'int' && f.declaration === 'int' &&
       !f.resources && !f.usesFinite && !f.deep && !f.service && !f.unit &&
       !f.maybe && !f.fields && !f.externalIO && !f.when && !f.domain &&
       !f.nonzero && !f.num && !f.flow && !f.wraps && !f.assertions.length &&
       !f.requires.length && !f.handled?.length && !f.failures?.length &&
       !f.hazards?.size && f.params.length === 1 && f.body.length === 4);
  node(f.returns,undefined,'type declaration');
  need(f.returns.declaration === 'int' && f.returns.type === 'int');
  const [p] = f.params;
  node(p,undefined,'name type declaration floor');
  need(p.type === 'int' && p.declaration === 'int' &&
       (p.floor === undefined || p.floor === 0n));
  for (const d of f.demands || []) {
    op(d,'>=');
    name(d.a,p.name);
    literal(d.b,0n,0n);
  }
  const [counter,acc,loop,result] = f.body;
  variable(counter);
  variable(acc);
  const x = counter.name, y = acc.name;
  const ids = new Set([p.name,x,y]);
  need(ids.size === 3);
  name(counter.e,p.name);
  let initial = literal(acc.e,1n,999999999n);
  node(loop,'while','e body lowered');
  op(loop.e,'>');
  name(loop.e.a,x);
  const stop = literal(loop.e.b,0n,4096n);
  need(loop.body.length === 2 || loop.body.length === 3);
  const [multiply,step] = loop.body.slice(-2);
  store(multiply,y);
  op(multiply.e,'*');
  const {a,b} = multiply.e;
  if (a.name === x) { name(a,x); name(b,y); }
  else { name(a,y); name(b,x); }
  store(step,x);
  if (loop.body.length === 2) decrement(step.e,x);
  else {
    const [next] = loop.body;
    node(next,'let','type name e');
    need(next.type === 'int' && !ids.has(next.name));
    decrement(next.e,x);
    name(step.e,next.name);
  }
  node(result,'return','e');
  if (result.e.k === 'name') name(result.e,y);
  else {
    op(result.e,'*');
    name(result.e.a,y);
    initial *= literal(result.e.b,1n,999999999n);
    need(initial < 1000000000n);
  }
  return {stop,initial};
}

module.exports = function decimalProduct(functions, header) {
  if (functions.length !== 1) return null;
  let plan;
  try { plan = product(functions[0]); }
  catch (err) { if (err === skip) return null; throw err; }

  return header('early.h').replace('#include "linux_cli.h"',()=>header('linux_cli.h')) + `
// Each leaf contains the initial value or a group of at least four factors,
// except for a possibly shorter final group. 4096^4 < 10^16. A product of
// a and b limbs uses at most a+b limbs, so every level fits in 1025 slots.
constexpr size_t capacity = 1 + 4096 / 4;
constexpr uint64_t base = 10000000000000000ULL;
using wide = __uint128_t;

// A column sums at most 512 products below base^2. The quotient fits in
// uint64_t, so a single unsigned x86 divide suffices without libgcc or TLS.
static inline uint64_t split_column(wide x, uint64_t& rem) {
    uint64_t quotient;
    __asm__("divq %4" : "=a"(quotient), "=d"(rem)
            : "a"(uint64_t(x)), "d"(uint64_t(x >> 64)), "r"(base) : "cc");
    return quotient;
}

// Expand a zero-padded block of eight digits, little-endian x86-64.
// Within each 32-bit lane (0..9999), 5243/2^19 rounds 1/100 up with
// error < 0.01 after multiplication. In each 16-bit lane (0..99),
// 205/2^11 similarly gives exact floor division by ten. Neither product
// spills into its neighbour, and the masks remove bits shifted across lanes.
static inline void print8(char *p, uint32_t d) {
    const uint64_t x = (uint64_t(d % 10000) << 32) | (d / 10000);
    const uint64_t hi = (x * 5243 >> 19) & 0x7f0000007f;
    const uint64_t y = hi | ((x - 100 * hi) << 16);
    const uint64_t tens = (y * 205 >> 11) & 0x000f000f000f000f;
    const uint64_t ascii = 0x3030303030303030 + tens + ((y - 10 * tens) << 8);
    __builtin_memcpy(p, &ascii, 8);
}

extern "C" __attribute__((used,hot)) int raptor_attempt(long argc, char **argv) {
    if (argc != 2) return -1;
    const char *p = argv[1];
    int64_t n;
    if (!read_signed(p, n) || *p || n < 0 || n > 4096) return -1;
    uint64_t digits[capacity];
    uint16_t lengths[capacity];
    size_t count = 0;
    uint64_t current = ${plan.initial}u;
    unsigned k = ${plan.stop + 1n}u;
    for (;;) {
        while (k <= n) {
            uint64_t t;
            if (__builtin_mul_overflow(current, uint64_t(k), &t) || t >= base) break;
            current = t;
            ++k;
        }
        digits[count] = current;
        lengths[count++] = 1;
        if (k > n) break;
        if (k + 3 <= n) {
            current = uint64_t(k * (k + 1)) * ((k + 2) * (k + 3));
            k += 4;
        } else current = k++;
    }

    // Merge adjacent products in a balanced tree. Finish reading each
    // pair into columns before compacting its normalized limbs in place.
    while (count > 1) {
        size_t i = 0, read = 0, write = 0;
        for (; i + 1 < count; i += 2) {
            const size_t a = lengths[i], b = lengths[i + 1], start = write;
            const uint64_t *x = digits + read, *y = x + a;
            read += a + b;
            if (a == 1 && b == 1) {
                const wide t = wide(x[0]) * y[0];
                const uint64_t high = split_column(t, digits[write++]);
                if (high) digits[write++] = high;
            } else {
                wide columns[capacity];
                for (size_t j = 0; j < b; ++j) columns[j] = wide(x[0]) * y[j];
                for (size_t h = 1; h < a; ++h) {
                    const uint64_t u = x[h];
                    #pragma GCC unroll 4
                    for (size_t j = 0; j + 1 < b; ++j) columns[h + j] += wide(u) * y[j];
                    columns[h + b - 1] = wide(u) * y[b - 1];
                }
                // Splitting columns independently keeps divq off the carry
                // chain. carry < 512 * base, so remainder + carry fits in u64.
                uint64_t carry = 0;
                #pragma GCC unroll 4
                for (size_t j = 0; j < a + b - 1; ++j) {
                    uint64_t rem;
                    const uint64_t high = split_column(columns[j], rem);
                    rem += carry;
                    carry = high + rem / base;
                    digits[write++] = rem % base;
                }
                if (carry) digits[write++] = carry;
            }
            lengths[i / 2] = write - start;
        }
        if (i < count) {
            const size_t left = lengths[i];
            for (size_t j = 0; j < left; ++j) digits[write++] = digits[read++];
            lengths[i / 2] = left;
        }
        count = (count + 1) / 2;
    }
    char text[16 * capacity + 1];
    char *end = text + sizeof(text), *q = end;
    *--q = '\\n';
    for (size_t i = 0; i < lengths[0]; ++i) {
        q -= 16;
        print8(q, digits[i] / 100000000);
        print8(q + 8, digits[i] % 100000000);
    }
    while (*q == '0') ++q; // Positive initial value and positive factors.
    // Commit once. Never retry after a partial write.
    return send_bytes(1, q, size_t(end - q)) ? 0 : error("WriteError");
}
`;
};
