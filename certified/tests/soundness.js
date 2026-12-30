'use strict';
// node certified/tests/soundness.js --lean
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const os=require('node:os'),cp=require('node:child_process'),crypto=require('node:crypto');
const R=require('../src/engine');
const root=path.resolve(__dirname,'../..'),cli=path.join(root,'certified/src/raptor');
const read=p=>fs.readFileSync(path.join(root,p),'utf8');
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-core-tests-'));
const src=path.join(dir,'input.rap'),out=path.join(dir,'checked.lean');
const demo=read('examples/safety/sound.rap'),million=read('examples/range-sums.rap');
const div=read('examples/safety/guarded.rap');
const pipeline=[
 'def square(x):','    return x*x',
 'def even(x):','    return x%2 == 0',
 'def total(xs: int[]):','    return sum(map(square, filter(even, xs)))'].join('\n');
const head='def first(xs: int[]):\n    if len(xs) == 0:\n        return 0\n    return xs[0]';
const update='def write(xs: int[=1]):\n    xs[0] = 4\n    return 0';
function invoke(source,argv=[],env={}){
 fs.writeFileSync(src,source);
 const child=cp.spawnSync(process.execPath,[cli,'prove-sound',src,'--output',out,...argv],
  {encoding:'utf8',timeout:135000,env:{...process.env,...env}});
 if(child.error)throw child.error;
 return child;
}
function decline(source,argv,reason,env){
 const r=invoke(source,argv,env);
 assert.notEqual(r.status,0,source);
 assert.equal(r.stdout,'');
 assert.match(r.stderr,reason);
 assert.equal(fs.existsSync(out),false);
}
function accept(source,args,value){
 const r=invoke(source,args===undefined?[]:['--args',args]);
 assert.equal(r.status,0,r.stderr);
 const data=JSON.parse(r.stdout),lean=fs.readFileSync(out,'utf8');
 assert.equal(data.ok,true);
 assert.equal(data.sample,value);
 assert.equal(data.certificateSha256,crypto.createHash('sha256').update(lean).digest('hex'));
 assert.doesNotMatch(lean,/\bsorry\b|\baxiom\b|\bnative_decide\b/);
 fs.unlinkSync(out);
 return lean;
}
function mustFailInLean(lean,from,to){
 const changed=lean.replace(from,to);
 assert.notEqual(changed,lean);
 fs.writeFileSync(out,changed);
 const r=cp.spawnSync(process.env.RAPTOR_LEAN||'lean',['-DwarningAsError=true',out],
  {encoding:'utf8',timeout:120000});
 if(r.error)throw r.error;
 assert.equal(r.status,1,r.stdout+r.stderr);
 assert.match(r.stdout+r.stderr,/decide|false|rfl|reflexivity|type mismatch/);
 fs.unlinkSync(out);
}
try{
 assert.equal(R.check(update).ok,true);
 assert.equal(R.certify(update).code,'Effects');
 assert.match(R.proofTerm(million).models[0].body,/\.range/);
 assert.match(R.proofTerm(pipeline).models[2].body,/\.fold/);
 assert.match(R.proofTerm(head).models[0].body,/\.ifLong 0 1 /);
 assert.match(R.proofTerm(demo).models[1].body,/\.splitZero/);
 assert.deepEqual(R.proofTerm(div).models[0].nz,[false,true]);
 assert.deepEqual(R.proofTerm('def second(xs: int[=2]):\n    return xs[1]').models[0].bounds,[2]);
 for(const s of [update,'def echo(x: u8) -> u8:\n    return x','def f(x):\n    print(x)\n    return x'])
  decline(s,[],/ProofUnsupported/);
 decline('def unsafe_div(a,b):\n    return a/b',[],/DivideByZero/);
 decline('def read(xs: int[]):\n    return xs[0]',[],/OutOfBounds/);
 decline(div,['--args','[1,0]'],/Invalid|zero/i);
 decline(demo,[],/Lean did not finish/,{RAPTOR_LEAN:path.join(dir,'missing-lean')});
 decline(demo,[],/did not verify/,{RAPTOR_LEAN:'true'});
 if(process.argv.includes('--lean')){
  const a=accept(demo,'[[-3,0,4,5],2]','20');
  mustFailInLean(a,'= some (20) :=','= some (21) :=');
  const b=accept(div,'[-17,3]','-5');
  mustFailInLean(b,'Sound [] [false, true]','Sound [] [false, false]');
  const joined=['def forty(x):\n    return x+(5*8)',head,'def series(n):\n    return sum(i%5 for i in range(-2,n))',pipeline].join('\n');
  const c=accept(joined,'[[-4,-1,0,5,6]]','52');
  assert.match(c,/theorem program4_bool/);
  mustFailInLean(c,'.read 0 0','.read 0 1');
  accept('def subtract(a,b):\n    return a-b\ndef f(a,b):\n    return subtract(b,a+1)',
   '[9007199254740993,7]','-9007199254740987');
  accept(head,'[[]]','0');
  const optimized=accept('def squares(n):\n    return sum(i*i for i in range(n))\n'+million,'[]','333332833333500000');
  assert.match(optimized,/square_dynamic 0 B ρ/);
  assert.match(optimized,/square_const 1000000 B ρ/);
  mustFailInLean(optimized,'def program1_vm : Term := (.lit (333332833333500000))','def program1_vm : Term := (.lit (333332833333500001))');
  console.log('PASS Lean progress, preservation, Boolean results, sample agreement and 4 rejected proof changes');
 }
 console.log('PASS checked projection, strict effect refusal, diagnostics and missing prover handling');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
