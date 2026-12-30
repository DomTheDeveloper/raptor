'use strict';
// New processes must be able to reuse each stage without the in-process
// checker caches. Compare the entire reply, including proofs and emitted code.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {execFileSync}=require('node:child_process');
const home=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'raptor-stages-'));
const root=path.join(home,'layers-v1'),cache={root,namespace:'a'.repeat(64)};
const front=path.join(__dirname,'../../core/front.js');
const src='def f(x: u8) -> int:\n    return x + 3\n';
const plan={plan:true,mode:'auto',src},request={...plan,cache};
const run=input=>JSON.parse(execFileSync(process.execPath,[front],{input:JSON.stringify(input)}));
const drop=layer=>fs.rmSync(path.join(root,layer),{recursive:true});
const entries=layer=>fs.readdirSync(path.join(root,layer)).map(file=>path.join(root,layer,file));
try{
 const clean=run(plan);
 assert.ok(clean.g.ok&&clean.native.ok);
 assert.ok(!clean.cacheStats&&!fs.existsSync(root));
 function compare(){
  const {cacheStats,...reply}=run(request);
  assert.deepEqual(reply,clean);
  return cacheStats;
 }
 const cold=compare();
 for(const layer of ['source','types','safety']){
  assert.ok(cold[layer].misses);
  assert.ok(entries(layer).length);
 }
 assert.ok(compare().safety.hits);
 drop('safety');
 assert.ok(compare().types.hits);
 drop('safety');drop('types');
 assert.ok(compare().source.hits);

 // Bit rot is a miss, and the replacement is reusable.
 for(const file of entries('safety'))fs.writeFileSync(file,'truncated');
 assert.ok(compare().safety.misses);
 assert.equal(compare().safety.misses,0);
 const unsafe=src.replace('x + 3','3 / x');
 const refused=run({...request,src:unsafe});
 assert.equal(refused.g.code,'DivideByZeroError');
 assert.equal(refused.cacheStats.safety.hits,0);
 assert.equal(run({...request,candidate:unsafe}).rewritten,false);

 // Different namespaces and uncached requests in one worker remain isolated.
 const next={...request,cache:{root,namespace:'b'.repeat(64)}};
 const lines=[next,next,plan].map(x=>JSON.stringify(x)).join('\n')+'\n';
 const [first,second,plain]=execFileSync(process.execPath,[front,'--watch'],{input:lines,encoding:'utf8'})
  .trim().split('\n').map(line=>JSON.parse(line));
 assert.ok(first.cacheStats.source.misses);
 assert.equal(second.cacheStats.source.misses,0);
 assert.ok(second.cacheStats.safety.hits);
 assert.deepEqual(plain,clean);

 // Even a matching entry behind a symlink is never used or replaced.
 const moved=path.join(home,'saved');
 fs.renameSync(path.join(root,'safety'),moved);
 fs.symlinkSync(moved,path.join(root,'safety'));
 const skipped=compare().safety;
 assert.ok(skipped.misses&&!skipped.hits);
 assert.ok(fs.lstatSync(path.join(root,'safety')).isSymbolicLink());
 console.log('PASS persistent frontend caches, invalidation, corruption, watch isolation and refusal.');
}finally{fs.rmSync(home,{recursive:true,force:true})}
