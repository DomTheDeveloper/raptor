'use strict';
// From the repository root run node tests/objects.js [--native].
const assert = require('node:assert/strict');
const R = require('../certified/src/engine.js');
const VM = require('../certified/src/vm.js');
const RC = require('../certified/src/perceus.js');
const emit = require('../certified/src/emit.js');
const inputs = [0n, 33n, -7n, (1n << 63n) - 1n, -(1n << 110n)];
const schema = 'object User:\n    name: text\n    age: int\n';
const start = ['var user = User("Dominic", x)', 'var other = user'];
const program = (body, before = schema) =>
  before + 'halt def demo(x: int) -> int:\n    ' + body.join('\n    ') + '\n';
const native = [];
let comparisons = 0;
function check(src, expected, counts, lines = []) {
  const fns = R.compile(src), fn = fns.at(-1);
  for (const x of inputs) {
    const reference = [], optimized = [], rcStats = {};
    const a = VM.execute(fns, [x], {perceus:false, writeLine:s=>reference.push(s)});
    const b = VM.execute(fns, [x], {rcStats, writeLine:s=>optimized.push(s)});
    assert.deepEqual(b, a, src);
    assert.equal(a.ok, true, src);
    assert.equal(a.value, expected(x), src);
    assert.deepEqual(optimized, lines, src);
    assert.deepEqual(reference, lines, src);
    assert.equal(rcStats.frees, rcStats.allocations, src);
    for (const [key, n] of Object.entries(counts))
      assert.equal(rcStats[key], n, key+'\n'+src);
    ++comparisons;
  }
  const out = emit(src);
  assert.equal(out.ok, true, out.message+'\n'+src);
  native.push({code:out.code, expected, lines});
  return fn;
}
const live = check(program([...start, 'other.age = 34', 'return user.age + other.age']),
                   x=>x+34n, {duplicates:1, detaches:1, allocations:2});
assert.ok(live.body.some(s=>s.k==='for'));
assert.ok(RC.lower(live).some(s=>s.k==='rcDup'));
assert.ok(native[0].code.includes('.use_count()'));
check(program([...start, 'other.age += 1', 'return other.age']),
      x=>x+1n, {moves:1, duplicates:0, detaches:0});
check(program([...start, 'let old = user.age', 'other.age += 1', 'return other.age + old']),
      x=>2n*x+1n, {duplicates:1, detaches:0});
check(program([...start, 'var third = other', 'if x < 0:', '    user.age += 4',
               'else:', '    other.age += 5', 'return user.age + other.age + third.age']),
      x=>3n*x+(x<0n?4n:5n), {duplicates:2, detaches:1});
check(program([...start, 'let first = user.name', 'var label = first', 'label = "Lin"',
               'other.name = label', 'print(user.name)', 'print(other.name)',
               'if other.name != "Lin" or user.name != "Dominic":', '    return -1',
               'return len(other.name) + len(user.name)']),
      ()=>10n, {duplicates:1, detaches:1}, ['Dominic','Lin']);
check(program([...start, 'other.name = "Another"', 'if other == user:', '    return -1',
               'other.name = user.name', 'if other == user:', '    return 1', 'return 0']),
      ()=>1n, {duplicates:1, detaches:1});
check(program(['var pair = Pair(User("A", x), User(name="B", age=12))',
               'var other = pair', 'other.first.age += 2',
               'other = Pair(other.second, other.first)',
               'return pair.first.age + other.second.age + other.first.age'],
              schema+'record Pair:\n    first: User\n    second: User\n'),
      x=>2n*x+14n, {duplicates:1, detaches:1});
check(program(['let user = make(x)', 'var other = user', 'other.age = 11',
               'return user.age + read(other)'],
              schema+'halt def make(n: int) -> User:\n    return User("A", n)\n'+
              'halt def read(u: User) -> int:\n    return u.age + len(u.name)\n'),
      x=>x+12n, {duplicates:1, detaches:1});
check(program(['var p = Point(x, 7)', 'var q = p', 'for i in range(4):',
               '    q.x += i', 'return p.x + q.x'], 'record Point:\n    x: int\n    y: int\n'),
      x=>2n*x+6n, {duplicates:1, detaches:1});
check(program(['let p = Point(7)', 'var q = p', 'q.x = 9', 'return p.x + q.x'],
              'record Point:\n    x: u8\n'), ()=>16n, {allocations:0});
check(program(['var team = Team(User("A", x))', 'var user = team.first', 'var other = user',
               'other.age += 1', 'var ages = [user.age]', 'var more = ages',
               'more.append(other.age)', 'return ages[0] + more[1]'],
              schema+'object Team:\n    first: User\n'),
      x=>2n*x+1n, {duplicates:2, detaches:2, allocations:4});
function rejects(body, code, before) {
  const src = program(body, before);
  assert.equal(R.check(src).code, code, src);
}
for (const invalid of ['return other.name', 'return other[0]', 'return len(other)',
                       'return other.name + 1', 'return other.name == 7',
                       'other.name = 7', 'other.age = "34"', 'let n: int = user.name',
                       'var n: int = "x"', 'var u = User(7, x)', 'var u = User("A", "B")']) {
  rejects([...start, invalid, ...(invalid.startsWith('return')?[]:['return 1'])], 'TypeMismatch');
}
rejects([...start, 'other.missing = x', 'return 1'], 'Name');
rejects([start[0], 'let other = user', 'other.age = x', 'return 1'], 'Immutable');
rejects(['var u = User("A")', 'return 1'], 'Arity');
rejects(['var p = Point(7)', 'var q = p', 'q.x = 256', 'return p.x'],
        'Range', 'record Point:\n    x: u8\n');
assert.equal(R.check(schema+'halt def main(u: User) -> int:\n    return u.age\n').code,
             'Unsupported');
console.log(comparisons+' object VM comparisons, '+native.length+' native sources emitted');

if (process.argv.includes('--native')) {
  const fs = require('node:fs'), os = require('node:os'), path = require('node:path');
  const run = require('node:child_process').execFileSync;
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(),'raptor-objects-'));
  try {
    const file = path.join(tmp,'test.cpp'), exe = path.join(tmp,'test');
    for (const {code, expected, lines} of native) {
      fs.writeFileSync(file,code);
      run('g++',['-std=c++17','-O1','-g','-fsanitize=address,undefined',
                 '-fno-sanitize-recover=all','-fno-omit-frame-pointer','-no-pie',
                 file,'-o',exe,'-pthread','-lgmpxx','-lgmp']);
      for (const x of inputs) {
        const output = run(exe,[String(x)],{encoding:'utf8'}).trim();
        assert.equal(output, [...lines,String(expected(x))].join('\n'));
      }
    }
    console.log(native.length*inputs.length+' sanitized native runs passed');
  } finally { fs.rmSync(tmp,{recursive:true,force:true}); }
}
