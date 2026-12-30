'use strict';
// node certified/tests/compare.js --lean
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process'),crypto=require('node:crypto');
const cli=path.resolve(__dirname,'../src/compare.js');
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-compare-tests-'));
const files=['left.rap','right.rap','proof.lean'].map(f=>path.join(dir,f));
const [left,right,proof]=files;
const identity='def f(x):\n    return x';
function run(a,b,status,env={}){
 fs.writeFileSync(left,a);fs.writeFileSync(right,b);
 const p=cp.spawnSync(process.execPath,[cli,left,right,'--output',proof],
   {encoding:'utf8',timeout:135000,env:{...process.env,...env}});
 if(p.error)throw p.error;
 assert.equal(p.status,{equivalent:0,different:1,unknown:2}[status],p.stdout+p.stderr);
 const result=JSON.parse(p.stdout);
 assert.equal(result.status,status);
 assert.equal(fs.existsSync(proof),status==='equivalent');
 return result;
}
try{
 const missing={RAPTOR_LEAN:path.join(dir,'no-lean')};
 const d=run('def sub(a,b):\n    return a-b','def rev(b,a):\n    return a-b','different',missing);
 assert.deepEqual(d.left.parameters,['a','b']);
 assert.deepEqual(d.right.parameters,['b','a']);
 assert.deepEqual(d.args,['1','0']);
 assert.equal(d.leftValue,'1');assert.equal(d.rightValue,'-1');
 const huge=run('def f():\n    return 9223372036854775808','def g():\n    return 9223372036854775809','different');
 assert.deepEqual(huge.args,[]);
 assert.equal(huge.rightValue,'9223372036854775809');
 const branch=run('pure '+identity,'def g(x):\n    if x == 37:\n        return 0\n    return x','different',missing);
 assert.deepEqual(branch.args,['37']);
 const incomplete=run(identity,identity,'unknown',missing);
 assert.ok(incomplete.checked>0);
 assert.match(incomplete.reason,/Lean did not finish/);
 for(const other of ['def f(x,y):\n    return x','def f(x: int[0..4]):\n    return x',
   'def f(x: int[]):\n    return len(x)','def f(x):\n    print(x)\n    return x',
   'def f(x):\n    return 1/x'])
  assert.equal(run(identity,other,'unknown',missing).checked,undefined);
 if(process.argv.includes('--lean')){
  const beyond=run(identity,'def g(x):\n    if x+5 == 42:\n        return 0\n    return x','unknown');
  assert.ok(beyond.checked>0);
  assert.match(beyond.reason,/Lean did not verify/);
  const result=run('def dbl(x):\n    return x+x+(2*3)','def twice(z):\n    return 2*z+6','equivalent');
  const text=fs.readFileSync(proof,'utf8');
  assert.equal(result.certificateSha256,crypto.createHash('sha256').update(text).digest('hex'));
  assert.match(text,/theorem equivalent \(x0 : Int\) : ∃ v/);
  assert.doesNotMatch(text,/\bsorry\b|\baxiom\b|\bnative_decide\b/);
  const changed=text.replace(/def rightVM : Term := .*/,'def rightVM : Term := (.lit (0))');
  assert.notEqual(text,changed);
  fs.writeFileSync(proof,changed);
  const check=cp.spawnSync(process.env.RAPTOR_LEAN||'lean',['-DwarningAsError=true',proof],
    {encoding:'utf8',timeout:120000});
  if(check.error)throw check.error;
  assert.equal(check.status,1,check.stdout+check.stderr);
  assert.match(check.stdout+check.stderr,/error:/);
  console.log('PASS universal equivalence, rejected optimizer change and unsampled disagreement');
 }
 console.log('PASS positional witnesses, exact values, unsupported signatures and missing prover');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
