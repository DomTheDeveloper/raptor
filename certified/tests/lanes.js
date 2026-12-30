'use strict';
// Set SANITIZE=1 to add ASan and UBSan to both native binaries.
const assert = require('node:assert/strict');
const fs = require('node:fs'), os = require('node:os'), path = require('node:path'), cp = require('node:child_process');
const E = require('../src/engine'), VM = require('../src/vm'), emit = require('../src/emit');
const Lanes = require('../src/lanes'), kernels = require('../../bench/lanes/kernels');

for (const [params, expr] of [
  ['a, b', 'a + b'], ['a: i8, b: i8', 'a + b'],
  ['a: u8, b: u16', 'a + b'], ['a: u64, b: u64', 'a + b'],
  ['a: int[1..255], b: u8', 'a + b'], ['a: u8, b: int[0..200]', 'a + b'],
  ['a: u8, b: u8', 'a + a'], ['a: u8, b: u8', '(a + b) / 3'],
  ['a: u8, b: u8', '(a + b) % 255'], ['a: u8, b: u8', 'min(a + b, 200)'],
  ['a: wrap u8, b: wrap u8', '(a + b) / 2'],
  ['a: clamp u8, b: clamp u8', '(a + b) / 2']
]) {
  const source = `def f(${params}):\n    return ${expr}\n`;
  assert.equal(Lanes.emit(E.compile(source)[0]), null, source);
}
for (const source of [
  'def f(a: u8, b: u8):\n    require a <= 128\n    return a + b',
  'def f(a: u8, b: u8):\n    require a < b\n    return a + b',
  'def f(a: u8, b: u8):\n    require b != 0\n    return a + b',
  'def f(a: u8, b: u8) -> Result[u8]:\n    return a + b'
]) assert.equal(Lanes.emit(E.compile(source)[0]), null, source);

const native = [], calls = [], data = [];
let count = 0, seed = 0x89abcdef;
function random(mask) {
  seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
  return BigInt(seed) & mask;
}
function* inputs(bits) {
  if (bits === 8) {
    // Odd multiplier permutes the complete input space, mixing adjacent lanes.
    for (let k = 0; k < 65536; ++k) {
      const v = (40503 * k + 65535) & 65535;
      yield [BigInt(v >> 8), BigInt(v & 255)];
    }
  } else {
    const mid = 1n << BigInt(bits-1), mask = 2n*mid - 1n;
    const edge = [0n, 1n, 2n, mid-1n, mid, mid+1n, mask-2n, mask-1n, mask];
    for (const a of edge) for (const b of edge) yield [a,b];
    for (let i = 0; i < 8192; ++i) yield [random(mask), random(mask)];
  }
}
for (const {source, fns, name, bits, pattern, code, info} of kernels()) {
  const resultBits = pattern === 'add' ? 2 * bits : bits;
  assert.deepEqual(info, {pattern, input:'u'+bits, output:'u'+resultBits, lanes:256/resultBits, symbol:name+'_batch'});
  const cpp = emit(source, name);
  assert.equal(cpp.ok, true, cpp.message);
  assert.deepEqual(cpp.lanes, info);
  assert.ok(cpp.code.includes(Lanes.emit(fns[0], name).code));
  assert.ok(code.includes('extern "C" void ' + info.symbol));
  assert.ok(code.includes('__builtin_cpu_supports("avx2")'));
  assert.ok(code.includes('target("avx2")'));
  if (!native.length) {
    assert.ok(!emit(source, name, {fast:false}).lanes);
    assert.ok(!emit(source, name, {lanes:false}).lanes);
    assert.equal(Lanes.emit(fns[0], 'raptor_bad-name'), null);
  }
  native.push(code);
  const rows = [];
  for (const [a, b] of inputs(bits)) {
    const value = VM.execute(fns, [a,b]);
    assert.equal(value.ok, true);
    rows.push(a + ' ' + b + ' ' + value.value);
  }
  count += rows.length;
  data.push(rows.join('\n'));
  calls.push(`check("${name}", ${rows.length}, ${info.lanes}, ${info.symbol}, ${info.symbol}_scalar, ${name}_has_avx2());`);
}

native.push(String.raw`
#include <iostream>
#include <vector>
#include <cstdlib>

template<class T, class O> using Kernel = void (*)(const T *, const T *, O *, size_t);
template<class T, class O>
static void check(const char *name, size_t count, size_t lanes,
                  Kernel<T,O> batch, Kernel<T,O> scalar, bool avx2) {
#ifdef RAPTOR_NO_AVX2
    if (avx2) std::abort();
#elif (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
    if (avx2 != bool(__builtin_cpu_supports("avx2"))) std::abort();
#else
    if (avx2) std::abort();
#endif
    std::vector<T> x(count), y(count);
    std::vector<O> expected(count);
    for (size_t i = 0; i < count; ++i) {
        uint64_t a, b, z;
        if (!(std::cin >> a >> b >> z)) std::abort();
        x[i] = T(a); y[i] = T(b); expected[i] = O(z);
        if (expected[i] != z) std::abort();
    }
    batch(nullptr, nullptr, nullptr, 0);
    auto test = [&](size_t n) {
        // Offset pointers by different amounts. No spare input elements after n.
        std::vector<T> a(n+1), b(n+2);
        std::copy_n(x.begin(), n, a.begin()+1);
        std::copy_n(y.begin(), n, b.begin()+2);
        std::vector<O> z(n+2, O(73));
        for (auto fn : {scalar, batch}) {
            for (size_t i=0; i<n; ++i) z[i+1] = O(~expected[i]);
            fn(a.data()+1, b.data()+2, z.data()+1, n);
            if (z.front()!=73 || z.back()!=73) std::abort();
            for (size_t i=0; i<n; ++i) if (z[i+1] != expected[i]) {
                std::cerr << name << " n=" << n << " i=" << i << " expected "
                          << +expected[i] << " got " << +z[i+1] << '\n';
                std::abort();
            }
        }
        scalar(a.data()+1, a.data()+1, z.data()+1, n);
        std::vector<O> same(n);
        batch(a.data()+1, a.data()+1, same.data(), n);
        if (!std::equal(same.begin(), same.end(), z.begin()+1)) std::abort();
    };
    for (size_t n=0; n<=2*lanes+1; ++n) test(n);
    test(count);
}

int main() {
`, ...calls, `std::cout << (raptor_add8_has_avx2() ? "AVX2" : "portable") << '\\n';\n}`);
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'raptor-lanes-'));
try {
  // Full-domain bounds inferred from requirements also admit a packed entry.
  const inferred = 'def f(x, y):\n    require 0 <= x < 256\n    require 255 >= y >= 0\n    t = x + y\n    return t / 2\n';
  const entry = Lanes.emit(E.compile(inferred)[0], 'raptor_run', {external:true});
  assert.equal(entry.info.pattern, 'average');
  fs.writeFileSync(dir+'/example.rap', inferred);
  const cli = [path.join(__dirname, '../src/raptor'), 'emit-batch', dir+'/example.rap', dir+'/example.cpp'];
  const metadata = JSON.parse(cp.execFileSync(process.execPath, cli, {encoding:'utf8'}));
  assert.deepEqual(metadata, entry.info);
  assert.equal(fs.readFileSync(dir+'/example.cpp', 'utf8'), entry.code);
  assert.notEqual(cp.spawnSync(process.execPath, cli).status, 0); // refuses replacement
  fs.writeFileSync(dir+'/test.cpp', native.join('\n'));
  const build = disabled => {
    const args = ['-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror', dir+'/test.cpp', '-o', dir+'/test'];
    if (disabled) args.push('-DRAPTOR_NO_AVX2');
    if (process.env.SANITIZE) args.push('-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer', '-no-pie');
    cp.execFileSync(process.env.CXX || 'g++', args, {stdio:'inherit'});
    return cp.execFileSync(dir+'/test', [], {input:data.join('\n')+'\n', encoding:'utf8'}).trim();
  };
  const dispatch = build(false);
  assert.equal(build(true), 'portable');
  console.log('PASS', calls.length, 'native kernels,', count, 'VM oracle values per build,',
    dispatch, 'dispatch and forced portable, all tail lengths and aliased inputs.');
} finally {
  fs.rmSync(dir, {recursive:true, force:true});
}
