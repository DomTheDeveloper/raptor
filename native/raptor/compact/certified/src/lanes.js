'use strict';
// Pointwise map over a checked function. Every input bit pattern must be
// valid, since the typed buffer API has no error channel.
const W = require('./width');

function describe(fn) {
  const plan = W.plan(fn);
  if (!plan || plan.inputs.length !== 2 || fn.nonzero ||
      !['add', 'average', 'wrap_add', 'clamp_add'].includes(plan.pattern)) return null;
  const bits = plan.inputs[0].bits;
  if (![8, 16, 32].includes(bits)) return null;
  const max = (1n << BigInt(bits)) - 1n;
  if (!plan.inputs.every(p => p.type === 'u' + bits && !p.nonzero &&
      p.lo === '0' && p.hi === String(max))) return null;
  const wide = plan.pattern === 'add', outputBits = wide ? 2 * bits : bits;
  if (plan.output.type !== 'u' + outputBits ||
      fn.domain && (fn.domain[0] > 0n || fn.domain[1] < (wide ? max * 2n : max))) return null;
  return {plan, bits, lanes: 256 / outputBits};
}

// Each iteration stores 32 bytes. Wide sums read 16 bytes per input before
// zero-extension. In all other cases each load reads exactly 32 bytes.
function vector(pattern, w) {
  const load = arg => pattern === 'add'
    ? `_mm256_cvtepu${w}_epi${2*w}(_mm_loadu_si128(reinterpret_cast<const __m128i_u *>(${arg} + i)))`
    : `_mm256_loadu_si256(reinterpret_cast<const __m256i_u *>(${arg} + i))`;
  const lines = [`const __m256i x = ${load('a')};`, `const __m256i y = ${load('b')};`];
  const value = (id, expr) => lines.push(`const __m256i ${id} = ${expr};`);
  switch (pattern) {
    case 'add':
      value('z', `_mm256_add_epi${2*w}(x, y)`);
      break;
    case 'wrap_add':
      value('z', `_mm256_add_epi${w}(x, y)`);
      break;
    case 'average':
      value('diff', '_mm256_xor_si256(x, y)');
      if (w < 32) {
        // PAVG rounds up. Subtract one precisely on an odd sum.
        value('odd', `_mm256_and_si256(diff, _mm256_set1_epi${w}(1))`);
        value('z', `_mm256_sub_epi${w}(_mm256_avg_epu${w}(x, y), odd)`);
      } else {
        // x + y = 2*(x & y) + (x ^ y), so the halved sum fits.
        value('z', '_mm256_add_epi32(_mm256_and_si256(x, y), _mm256_srli_epi32(diff, 1))');
      }
      break;
    case 'clamp_add':
      if (w < 32) value('z', `_mm256_adds_epu${w}(x, y)`);
      else {
        // A carry occurred exactly when the unsigned wrapped sum is below x.
        value('sum', '_mm256_add_epi32(x, y)');
        value('fits', '_mm256_cmpeq_epi32(_mm256_max_epu32(x, sum), sum)');
        value('z', '_mm256_or_si256(sum, _mm256_xor_si256(fits, _mm256_set1_epi32(-1)))');
      }
      break;
  }
  lines.push('_mm256_storeu_si256(reinterpret_cast<__m256i_u *>(out + i), z);');
  return lines.join('\n        ');
}

const guard = '!defined(RAPTOR_NO_AVX2) && (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))';

function emit(fn, name = 'raptor_run', {external = false} = {}) {
  if (!/^raptor_[A-Za-z0-9_]{1,32}$/.test(name)) return null;
  const spec = describe(fn);
  if (!spec) return null;
  const {plan, bits, lanes} = spec, {pattern} = plan;
  const input = plan.inputs[0].type, output = plan.output.type;
  const symbol = name + '_batch';
  const params = `const ${W.ctype(input)} *a, const ${W.ctype(input)} *b, ${W.ctype(output)} *out, size_t n`;
  const scalar = W.scalar(plan, ['a[i]', 'b[i]']);
  const code = `// Pointwise ${pattern} over ${input}. Each buffer holds n elements.
// The two inputs may alias each other. Output must be disjoint from both.
// Compile for the baseline CPU. Only the guarded function enables AVX2.
#include <stdint.h>
#include <stddef.h>
#include <algorithm>
#if ${guard}
#include <immintrin.h>
#endif

static void ${symbol}_scalar(${params}) {
    for (size_t i = 0; i < n; ++i) out[i] = ${scalar};
}
#if ${guard}
static bool ${name}_has_avx2() {
    // GCC and Clang include OS support for saving YMM state in this test.
    return __builtin_cpu_supports("avx2");
}
__attribute__((target("avx2"), noinline))
static void ${symbol}_avx2(${params}) {
    size_t i = 0;
    for (; n - i >= ${lanes}; i += ${lanes}) {
        ${vector(pattern, bits)}
    }
    for (; i < n; ++i) out[i] = ${scalar};
}
#else
static inline bool ${name}_has_avx2() { return false; }
#endif

${external ? 'extern "C"' : 'static inline'} void ${symbol}(${params}) {
#if ${guard}
    if (n >= ${lanes} && ${name}_has_avx2()) {
        ${symbol}_avx2(a, b, out, n);
        return;
    }
#endif
    ${symbol}_scalar(a, b, out, n);
}
`;
  return {info: {pattern, input, output, lanes, symbol}, code};
}

module.exports = {emit};
