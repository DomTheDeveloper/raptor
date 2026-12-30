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
    const zero={entry:'pages',args:[0],expect:0};
    for(const expect of ['', ' ', '0x0','0b0','0.0']){
      assert.throws(()=>check({...zero,expect},p),/expected integer/);
    }
    assert.throws(()=>check({...zero,writes:false},p),/list of strings/);
    assert.throws(()=>check({...zero,...cfg.tests[2]},p),/exactly one/);
    assert(check({...zero,expect:'+0',writes:[]},p).ok);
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
    const warm=await suite(manifest,opts);
    assert(warm.results.every(t=>t.reused));
    assert.equal(warm.results[0].value,100n);
    const cached=i=>path.join(opts.cache,fresh.results[i].key+'.json');
    const damaged=JSON.parse(fs.readFileSync(cached(0),'utf8'));
    damaged.result.value='101';
    fs.writeFileSync(cached(0),JSON.stringify(damaged));
    fs.writeFileSync(cached(1),'{');
    const retried=await suite(manifest,opts);
    assert(retried.ok);
    assert.deepEqual(retried.results.map(x=>!!x.reused),[false,false,true,true]);
    assert.equal(retried.results[0].value,100n);
    const read=path.join(tmp,'read.rap');
    fs.writeFileSync(read,fs.readFileSync(read,'utf8').replace('return 25','return 26'));
    const edited=await suite(manifest,opts);
    assert(!edited.ok);
    assert.deepEqual(edited.results.map(x=>!!x.reused),[false,false,true,true]);
    assert.equal(edited.results[1].value,52n);
    await assert.rejects(suite(manifest,{timeout:1}),/Timeout/);
    const pair=`def even(n):
    if n <= 0:
        return 1
    return odd(n-1)

def odd(n):
    if n <= 0:
        return 0
    return even(n-1)
`;
    assert.deepEqual(link(pair).closure(['even']),['even','odd']);
    const inferred=`def identity(x):
    return x

def main():
    return identity(2)
`;
    // Exercise real cache hits, then edit outside the tested definition.
    async function invalidate(source,update,entry,arg,expect){
      const file=path.join(tmp,'program.rap');
      fs.writeFileSync(file,source);
      fs.writeFileSync(manifest,JSON.stringify({sources:['program.rap'],
        tests:[{name:entry,entry,args:[arg],expect}]}));
      assert((await suite(manifest,opts)).ok);
      assert((await suite(manifest,opts)).results[0].reused);
      fs.writeFileSync(file,update);
      const result=await suite(manifest,opts);
      assert(!result.ok&&!result.results[0].reused);
      return result.results[0];
    }
    const partner=await invalidate(pair,pair.replace('return 0','return 2'),'even',1,0);
    assert.equal(partner.value,2n);
    const caller=await invalidate(inferred,inferred.replace('identity(2)',
      '1 if identity(true) else 0'),'identity',2,2);
    assert.match(caller.error,/Invalid/);
    console.log('Service inference, contracts, isolation, shrinking, model exploration, timeout and selective replay passed');
  }finally{fs.rmSync(tmp,{recursive:true,force:true});}
}
test().catch(e=>{console.error(e);process.exitCode=1;});
