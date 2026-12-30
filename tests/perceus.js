'use strict';
// Run from the repository root with node tests/perceus.js [--native].
const R = require('../certified/src/engine.js');
const VM = require('../certified/src/vm.js');
const emit = require('../certified/src/emit.js');
const RC = require('../certified/src/perceus.js');
function check(b, message) { if (!b) throw Error(message); }
function program(lines) {
  return 'halt def demo(x: int) -> int:\n    ' + lines.join('\n    ') + '\n';
}
const start = ['var a: int[=1024] = x', 'var b = a'];
const input = [-3n, 0n, 1n, (1n<<63n)-1n, -(1n<<110n)];
let comparisons = 0;
const fixtures = [];
function compare(src, expected, stats, native = true) {
  const fns = R.compile(src);
  for (const x of input) {
    const rcStats = {};
    const a = VM.execute(fns, [x], {perceus:false});
    const b = VM.execute(fns, [x], {rcStats});
    check(a.ok && b.ok && a.value === b.value, 'VM disagreement for '+x+'\n'+src);
    if (expected) check(b.value === expected(x), 'bad result for '+x+'\n'+src);
    check(rcStats.allocations === rcStats.frees, 'unbalanced buffers\n'+src);
    check(rcStats.drops === rcStats.allocations - rcStats.detaches + rcStats.duplicates,
      'unbalanced owners\n'+src);
    const want = typeof stats === 'function' ? stats(x) : stats;
    for (const [key,n] of Object.entries(want)) {
      check(rcStats[key] === n, key+' expected '+n+', got '+rcStats[key]+'\n'+src);
    }
    comparisons++;
  }
  if (native) fixtures.push(src);
  return fns.at(-1);
}
const move = program([...start, 'b[0] = x + 1', 'return b[0]']);
const live = program([...start, 'b[0] = x + 1', 'return a[0] * 3 + b[0]']);
const last = program([...start, 'let old = a[0]', 'b[0] = x + 1', 'return old + b[0]']);
const branch = program([...start, 'if x < 0:', '    b[0] = 7', 'else:', '    b[0] = a[0] + 3', 'return b[0]']);
const moved = compare(move, x=>x+1n, {moves:1,duplicates:0,allocations:1,detaches:0});
compare(live, x=>4n*x+1n, {allocations:2,duplicates:1,detaches:1});
compare(last, x=>2n*x+1n, {allocations:1,duplicates:1,detaches:0});
compare(branch, x=>x<0n?7n:x+3n, {duplicates:1,detaches:0});
compare(program([...start, 'a[0] = x - 1', 'a[1] = 9', 'return a[0] + b[0]']),
        x=>2n*x-1n, {detaches:1,inPlace:1});
compare(program([...start, 'var c = b', 'a[0] = 1', 'b[0] = 2',
                 'return a[0] + b[0] + c[0]']), x=>x+3n, {duplicates:2,detaches:2});
compare(program([...start, 'for i in range(1024):', '    b[i] = a[i] + 1',
                 'return b[1023] - a[0]']), ()=>1n, {detaches:1,inPlace:1023});
compare(program([...start, 'if x < 0:', '    return a[0]', 'b[2] = 3', 'return b[2]']),
        x=>x<0n?x:3n, {detaches:0});
compare(program(['var a = [x, 1, 2]', 'var b = a', 'var total = 0', 'for y in a:',
                 '    total = total + y', '    a[2] = 8', 'return total + b[2]']),
        x=>x+11n, {detaches:1});
compare('halt def read(a: int[=3]) -> int:\n    return a[0]\n'+
        program(['var a = [x, x, x]', 'var b = a', 'b[0] = 3', 'return read(a) + b[0]']),
        x=>x+3n, {allocations:0});
compare(program(['var a: u8[=3] = 2', 'var b = a', 'b[0] = 3', 'return a[0] + b[0]']),
        ()=>5n, {allocations:0});
compare(program([...start,'return a[0] + b[1]']), x=>x*2n, {detaches:0,duplicates:1});
compare(program([...start, 'var c = b', 'c[0] = 8', 'return a[0] + c[0]']),
        x=>x+8n, {duplicates:1,moves:1,detaches:1});
compare(program([...start,'var c = a','var d = c','var e = b','e[0] = 99','return e[0] + d[0]']),
        x=>x+99n, {duplicates:1,moves:3,detaches:1});
compare(program([...start,'if x < 0:', '    b[0] = 7', '    return a[0] + b[0]',
                 'b[0] = a[0] + 1', 'return b[0]']),
        x=>x<0n?x+7n:x+1n, x=>({duplicates:1,detaches:x<0n?1:0}));
check(RC.lower(moved).some(s=>s.k==='rcMove') && moved.body.some(s=>s.k==='for'),
      'missing move or checked tree mutated');
check(!R.check(program([...start,'return b[1024]'])).ok, 'bounds check bypassed');
const observed = {}, meter = {};
check(R.run(move,[1],{meter,rcStats:observed}).ok && meter.steps>1024 &&
      observed.allocations===0, 'instrumentation must use original program');

// Generate different alias graphs, interleaved reads, moves, branch writes
// and updates to the original owner. Compare on machine and GMP-sized inputs.
let seed = 311;
function pick(n) {
  seed = (Math.imul(seed,1664525)+1013904223)>>>0;
  return (seed>>>8)%n;
}
for (let trial=0; trial<256; ++trial) {
  const names = ['a','b'];
  const body = ['var a = [x, 1, 2, 3]', 'var b = a'];
  const one = ()=>names[pick(names.length)];
  const cell = ()=>one()+'['+pick(4)+']';
  const write = ()=>cell()+' = '+cell()+' + '+(1+pick(7));
  for (let i=0; i<10; ++i) {
    const op=pick(4);
    if (op===0) {
      const n='v'+i;
      body.push('var '+n+' = '+one());
      names.push(n);
    } else if (op===1) body.push('if x < '+pick(3)+':', '    '+write(), 'else:', '    '+write());
    else body.push(write());
  }
  body.push('return '+Array.from({length:4},cell).join(' + '));
  const fn=compare(program(body), null, {}, false);
  check(RC.lower(fn)!==fn.body, 'did not optimize generated case '+trial);
}


// Inferred logical lengths can diverge after a copy even if storage is shared.
const dynamicCases = [
  [['var a = []','a.append(x)','var b = a','b.append(8)','return b[0] + b[1]'],
    x=>x+8n, {moves:1,detaches:0}],
  [['var a = [x, 3]','var b = a','b.append(8)','a[0] = 7','return b[0] + a[0] + b[2]'],
    x=>x+15n, {duplicates:1,detaches:1}],
  [['var a = [x, 3]','var b = a','a.append(1)','b.append(8)','return b[0] + a[2] + b[2]'],
    x=>x+9n, {duplicates:1,detaches:1}],
  [['var a = [x, 3]','var b = a','b.clear()','b.append(8)','return a[0] + b[0] + len(b)'],
    x=>x+9n, {duplicates:1,detaches:1}],
  [['var a = [x, 3]','var b = a','let v = b.pop()','b.append(8)','return a[1] + b[1] + v'],
    ()=>14n, {duplicates:1,detaches:1}],
  [['var a = []','for i in range(200):','    a.append(x+i)','var b = a',
            'b.append(8)','return a[199] + b[200]'],
    x=>x+207n, {duplicates:1,detaches:1,copiedElements:200}],
  [['var a = [x]','var b = a','var c = b','c.append(8)','a[0] = 7','return a[0] + c[0] + b[0]'],
    x=>x*2n+7n, {duplicates:2,detaches:2}],
  [['var a = []','a.append(x)','var b = a','if x < 0:','    b.append(3)',
            '    return a[0] + b[1]','b.append(9)','return b[0] + b[1]'],
    x=>x+(x<0n?3n:9n), {duplicates:1}],
  [['var a = []','var b = a','a.append(x)','b.append(3)','return a[0] + b[0]'],
    x=>x+3n,{duplicates:1,copiedElements:0,detaches:1}]
];
for (const [rows, answer, stats] of dynamicCases) compare(program(rows), answer, stats);
compare('object User:\n    name: text\n    age: int\n\n'+
        program(['var user = User("Dominic", x)', 'var other = user', 'other.age = 34',
                 'return user.age + other.age']), x=>x+34n, {duplicates:1,detaches:1});

const sources = fixtures.map(src=>{
  const out=emit(src);
  check(out.ok, 'native emission failed '+out.message+'\n'+src);
  return out.code;
});
check(sources[0].includes('std::move(w') && sources[0].includes('std::move(v'),
      'missing native move');
check(sources[1].includes('std::make_shared<std::vector<int64_t>>') &&
      sources[1].includes('std::make_shared<List>') && sources[1].includes('.use_count()'),
      'missing native ownership guards');
check(sources[2].includes('.reset();'), 'missing last-use drop');
console.log(comparisons+' successful VM comparisons, '+sources.length+' native sources emitted');

if (process.argv.includes('--native')) {
  const fs=require('node:fs'), os=require('node:os'), path=require('node:path');
  const run=require('node:child_process').execFileSync;
  const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-rc-'));
  try {
    const file=path.join(tmp,'test.cpp'), exe=path.join(tmp,'test');
    for (const [i,code] of sources.entries()) {
      fs.writeFileSync(file,code);
      run('g++',['-std=c++17','-O1','-g','-fsanitize=address,undefined',
                 '-fno-sanitize-recover=all','-fno-omit-frame-pointer','-no-pie',
                 file,'-o',exe,'-pthread','-lgmpxx','-lgmp']);
      for (const x of input) {
        const a=R.run(fixtures[i],[x],{perceus:false});
        const output=run(exe,[String(x)],{encoding:'utf8'}).trim();
        check(a.ok && output===String(a.value),'native case '+i+' failed on '+x);
      }
    }
    console.log(sources.length*input.length+' sanitized native runs passed');
  } finally { fs.rmSync(tmp,{recursive:true,force:true}); }
}
