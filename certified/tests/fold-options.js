// Run each selection in a fresh process, just as a CLI build does.
'use strict';
const assert=require('node:assert/strict'),cp=require('node:child_process');
const env={...process.env};
delete env.RAPTOR_EXPERIMENTAL_FOLDS;
function run(value){
  const name=require.resolve('../src/experiments');
  const code='console.log(JSON.stringify(Object.entries(require('+JSON.stringify(name)+')).filter(([,v])=>v).map(([k])=>k).sort()))';
  return cp.spawnSync(process.execPath,['-e',code],{encoding:'utf8',
    env:value===undefined?env:{...env,RAPTOR_EXPERIMENTAL_FOLDS:value}});
}
for(const [raw,expect] of [[undefined,[]],['',[]],[' blocks,carry,blocks ',['blocks','carry']],
    ['all',['blocks','buckets','carry','digits','span']]]){
  const r=run(raw);
  assert.equal(r.status,0,r.stderr);
  assert.deepEqual(JSON.parse(r.stdout),expect);
}
const typo=run('incorrect');
assert.notEqual(typo.status,0);
assert.match(typo.stderr,/Unknown RAPTOR_EXPERIMENTAL_FOLDS/);
console.log('PASS default, explicit, combined and invalid fold selection');
