'use strict';
const assert=require('node:assert/strict');
const R=require('../src/engine'),Smart=require('../src/smart');
const prefix='def f(x):\n    require 0 <= x <= 20\n';
function test(body,pattern){
  const src=prefix+body;
  assert.ok(R.check(src).ok);
  for(const opts of [{effort:60000},{deep:true}]){
    const result=Smart.find(src,opts);
    assert.ok(!result.error);
    if(pattern)assert.match(result.source,pattern);
    else assert.equal(result.source,src);
    for(let i=-1n;i<=21n;i++){
      assert.deepEqual(R.run(result.source,[i]),R.run(src,[i]));
    }
  }
}
test('    y=x+1  # y=22\n    y = y + 2\n    return y',
  /var y: int\[1\.\.23\]=x\+1  # y=22\n    y = y \+ 2/);
test('    y = x\n    if x > 2:\n        y = x * x\n    return y',
  /var y: int\[0\.\.400\] = x\n    if x > 2:\n        y = x \* x/);
test('    ok = x >= 10\n    return 1 if ok else 2');
test('    y = [x, 2]\n    return y[0]');
test('    y = x\n    y = y + 2\n    return y\ndef g(x):\n    require 0 <= x <= 20\n    y = f(x)\n    return y',
  /var y: int\[0\.\.22\] = x\n    y = y \+ 2[\s\S]*var y: int\[2\.\.22\] = f\(x\)/);
for(const [source,code] of [
  ['    x = x + 1\n    return x','Immutable'],
  ['    y = x\n    return 1 / (y - y)','DivideByZero'],
]){
  const src=prefix+source;
  assert.equal(R.check(src).code,code);
  const result=Smart.find(src,{effort:60000});
  assert.equal(result.error.code,code);
  assert.equal(result.source,src);
}
console.log('PASS first assignments, updates, branch writes, arrays, bools, function scopes and unchanged failures');
