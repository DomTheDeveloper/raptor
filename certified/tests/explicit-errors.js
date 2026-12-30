'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const R=require('../src/errors');
const example=name=>fs.readFileSync(path.join(__dirname,'../../examples/safety',name+'.rap'),'utf8');
const divide=example('divide'),guarded=example('guarded'),recover=example('recover');
const strict=s=>R.certify(s,{scalar:true});
function refusal(report,code,line){
  assert.equal(report.ok,false);
  assert.equal(report.code,code);
  if(line!==undefined)assert.equal(report.line,line);
}

assert.equal(R.check(divide).fallible,true);
assert.deepEqual(R.check(divide).errors,['DivideByZeroError']);
assert.deepEqual(R.check(recover).errors,[]);
assert.equal(R.check(recover).fallible,false);
refusal(R.run(divide,[12,0]),'DivideByZeroError',3);
refusal(R.run(guarded,[12,0]),'InvalidError',1);
for(let a=-8;a<=8;a++)for(let b=-5;b<=5;b++){
  const value=b===0?19n:BigInt(a)/BigInt(b);
  assert.deepEqual(R.run(recover,[a,b,19]),{ok:true,value});
  if(b!==0)assert.deepEqual(R.run(divide,[a,b]),R.run(guarded,[a,b]));
}

refusal(R.check('def f(x,y):\n    return x/y'),'DivideByZeroError',2);
refusal(R.check(guarded+'\ndef use(x,y):\n    return divide(x,y)'),'NonzeroError',6);
refusal(R.check(recover.replace('err(DivideByZero)','err(Invalid)')),'UnhandledError');
refusal(R.check(divide.replace('DivideByZero','Unlisted')),'UnknownError',3);
for(const body of ['divide(a,b)\n    return 7','x = divide(a,b)\n    return x','return divide(a,b)']){
  refusal(R.check(divide+'\ndef use(a,b):\n    '+body),'DivideByZeroError',7);
}
const forward=divide+'\ndef use(a,b) -> Result[int]:\n    return divide(a,b)?';
refusal(R.run(forward,[1,0]),'DivideByZeroError');
assert.equal(R.run(forward,[12,4]).value,3n);
const exit=expr=>'def f(a,b):\n    if a == 0:\n        return error(Invalid)\n    return '+expr;
for(const expr of ['a / b','wrap u8(a / b)','clamp u8(a / b)'])
  refusal(R.check(exit(expr)),'DivideByZeroError',4);
refusal(R.run(exit('wrap u8((a / b)?)'),[1,0]),'DivideByZeroError',4);
refusal(R.run(exit('a == b'),[0,0]),'InvalidError',3);
assert.equal(R.run(exit('a == b'),[2,2]).value,1n);
assert.equal(R.run(exit('a == b'),[2,1]).value,0n);
const lookup='def at(xs: int[], i):\n    if i < 0:\n        return error(Invalid)\n    return xs[i]';
refusal(R.check(lookup),'OutOfBoundsError',4);
refusal(R.run(lookup+'?',[[],0]),'OutOfBoundsError',4);

assert.deepEqual(strict(guarded).witnesses,[{function:'divide',inputs:{a:'0',b:'1'}}]);
refusal(strict(divide),'EffectsError');
refusal(strict(recover),'EffectsError');
const empty='def unseen(x: int[0..1]):\n    require x != 0 and x != 1\n    return x\n';
refusal(strict(empty+'\ndef main():\n    return 9'),'EmptyDomainError',2);
refusal(strict('def f(x):\n    require x*x == 1369\n    return 7'),'WitnessUnknownError',2);
const handled='def f(x):\n    match 9 / x:\n        ok(v):\n            return v\n        err(DivideByZero):\n            return 0';
assert.ok(strict(handled).ok);
refusal(strict(handled.replace('DivideByZero','_')),'WildcardError',2);
refusal(strict('def f(x):\n    return clamp u8(x)'),'ArithmeticPolicyError');
refusal(strict('def f(x: u8):\n    var y: wrap u8 = x + 1\n    return y'),'ArithmeticPolicyError');
assert.ok(strict('def f(x: u8):\n    var y: u8 = x\n    return y').ok);
console.log('PASS explicit exits, ignored errors, checked propagation, arithmetic policies and strict certification');
