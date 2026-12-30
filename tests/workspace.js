'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {link,suite,check}=require('../core/workspace');
const root=path.join(__dirname,'../examples/services');
async function test(){
  const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-services-'));
  try{
    fs.cpSync(root,tmp,{recursive:true});
    const manifest=path.join(tmp,'raptor.json');
    const cfg=JSON.parse(fs.readFileSync(manifest,'utf8'));
    const join=()=>cfg.sources.map(file=>fs.readFileSync(path.join(tmp,file),'utf8')).join('\n');
    assert.throws(()=>link(join(),{page_budget:[]}),/requires Files/);
    const p=link(join(),cfg.allow);
    assert.deepEqual(p.graph.get('page_size').callers,['page_budget']);
    assert.deepEqual(p.graph.get('page_budget').needs,['Files']);
    assert.deepEqual(p.graph.get('fits').needs,[]);
    assert.throws(()=>check({...cfg.tests[3],step:'page_budget'},p),/pure/);
    assert.equal(check({...cfg.tests[3],limit:2},p).verdict,'inconclusive');
    const broken=link(join().replace('return action','return action+2').replace('(rows + 24)','rows'));
    const fail=check(cfg.tests[2],broken);
    assert.equal(fail.ok,false);
    assert.deepEqual(fail,check(cfg.tests[2],broken));
    assert(fail.counterexample[0]<fail.original[0]);
    assert.equal(broken.call('fits',fail.counterexample).value,0n);
    assert.deepEqual(check(cfg.tests[3],broken).trace,[{state:0,action:undefined},{state:3,action:1}]);
    const opts={jobs:3,cache:path.join(tmp,'cache')};
    const fresh=await suite(manifest,opts);
    assert(fresh.ok&&fresh.results.every(t=>!t.reused));
    assert((await suite(manifest,opts)).results.every(t=>t.reused));
    const read=path.join(tmp,'read.rap');
    fs.writeFileSync(read,fs.readFileSync(read,'utf8').replace('return 25','return 26'));
    const edited=await suite(manifest,opts);
    assert(!edited.ok);
    assert.deepEqual(edited.results.map(x=>!!x.reused),[false,false,true,true]);
    assert.equal(edited.results[1].value,52n);
    await assert.rejects(suite(manifest,{timeout:1}),/Timeout/);
    console.log('Service inference, contracts, isolation, shrinking, model exploration, timeout and selective replay passed');
  }finally{fs.rmSync(tmp,{recursive:true,force:true});}
}
test().catch(e=>{console.error(e);process.exitCode=1;});
