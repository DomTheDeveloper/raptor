'use strict';
// Run from the repository root with node tests/inference.js.
const assert = require('node:assert/strict');
const R = require('../certified/src/engine.js');
const VM = require('../certified/src/vm.js');

const program = (lines, signature = 'halt def demo() -> int:') =>
  signature + '\n    ' + lines.join('\n    ') + '\n';
let examples = 0;
function example(lines, expected, rooms, signature, args = []) {
  const src = program(lines, signature), fns = R.compile(src);
  if (rooms) assert.deepEqual(fns.at(-1).vectors.lists.map(v => v.capacity), rooms, src);
  for (const perceus of [false, true]) {
    const result = VM.execute(fns, structuredClone(args), {perceus});
    assert.equal(result.ok, true, src);
    assert.equal(result.value, expected, src);
  }
  examples++;
}
function reject(lines, code) {
  const src = program(lines), result = R.check(src, {machine:false});
  assert.equal(result.ok, false, src);
  assert.equal(result.code, code, src);
  examples++;
}

example(['var xs = []', 'return len(xs)'], 0n, [1]);
example(['return size([])'], 0n, [1],
        'halt def size(xs: int[]) -> int:\n    return len(xs)\nhalt def demo() -> int:');
example(['var xs = []', 'xs.append(42)', 'return xs[0]'], 42n, [1]);
example(['var a = [11]', 'var b = a', 'b.append(42)', 'b[0] = 3',
         'return a[0] + b[0] + b[1]'], 56n, [1, 2]);
example(['var a = []', 'append(a, 1)', 'var b = a', 'append(b, 42)',
         'a.clear()', 'return len(a) + b[0] + b[1]'], 43n, [1, 2]);
example(['var a = [1, 2]', 'var b = a[:]', 'b.append(3)', 'return b[2]'], 3n, [3]);
example(['var a = [1]', 'a = [2, 3]', 'a.replace(0, 7)', 'return a.pop() + a[0]'], 10n, [2]);
example(['var a = []', 'a.append(true)', 'return 7 if a[0] else 9'], 7n, [1]);
example(['var a = []', 'var b = a', 'b.append(true)', 'return 7 if b[0] else 9'], 7n, [1, 1]);
example(['var a = []', 'a = [true]', 'return 7 if a[0] else 9'], 7n, [1]);
example(['var a: bool[] = [true]', 'a.append(false)', 'return 7 if a.pop() else 9'], 9n, [2]);
example(['list a: int[] = []', 'a.append(42)', 'return a[0]'], 42n, [1]);
example(['var a = []', 'for i in range(100000):', '    a.append(i)', 'return len(a)'],
        100000n, [100000]);
example(['var a = []', 'for i in range(20):', '    for j in range(64):',
         '        a.append(i + j)', 'return len(a)'], 1280n, [1280]);
example(['var a = []', 'while len(a) < 12:', '    a.append(len(a))', 'return len(a)'], 12n, [12]);
example(['var a = []', 'for i in range(-2, n):', '    a.append(i)', 'return len(a)'],
        25n, [2002], 'halt def demo(n: int[0..2000]) -> int:', [23n]);
example(['var a = xs', 'a.append(42)', 'return len(a)'], 3n, [21],
        'halt def demo(xs: int[20]) -> int:', [[1n, 2n]]);
example(['var a = xs', 'a.append(42)', 'return a[-1]'], 42n, [1000001],
        'halt def demo(xs: int[]) -> int:', [[1n, 2n]]);
example(['return sum(xs)'], 3n, null, 'halt def demo(xs: int[]) -> int:', [[1n, 2n]]);
example(['var a = []', 'push(a, 22)', 'return a[0]'], 22n, [1],
        'halt def push(xs: int[], x: int):\n    xs.append(x)\nhalt def demo() -> int:');
example(['var a = make(11)', 'return len(a)'], 1n, null,
        'halt def make(x: int) -> int[]:\n    var a = []\n    a.append(x)\n    return a\nhalt def demo() -> int:');

reject(['let a = []', 'a.append(42)', 'return len(a)'], 'Immutable');
reject(['var a = []', 'return a[0]'], 'OutOfBounds');
reject(['var a = []', 'a[0] = 42', 'return len(a)'], 'OutOfBounds');
reject(['var a = []', 'return a.pop()'], 'Empty');
reject(['list a: int[1] = [1]', 'a.append(2)', 'return len(a)'], 'Capacity');
reject(['var a: u8[] = []', 'a.append(256)', 'return a[0]'], 'Range');
reject(['var a: int[] = [true]', 'return len(a)'], 'TypeMismatch');
reject(['var a = []', 'a.append(1)', 'a.append(true)', 'return len(a)'], 'TypeMismatch');
reject(['var a = []', 'a.append(1)', 'var b = [true]', 'a = b', 'return len(a)'], 'TypeMismatch');
reject(['var a = [1]', 'for x in a:', '    a.append(x)', 'return len(a)'], 'Immutable');
console.log(examples + ' array inference checks passed');
