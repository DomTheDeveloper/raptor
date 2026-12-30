'use strict';
const fs=require('node:fs'), assert=require('node:assert/strict');
const {compile}=require('./image.js');
const {join}=require('node:path');
const source=fs.readFileSync(join(__dirname,'examples/blur.rap'),'utf8');
const dir=process.argv[2];
const archived=JSON.parse(fs.readFileSync(join(__dirname,'fixtures/blur.json'),'utf8'));
const variants=[
 ['raptor_reference',{direct:true},'direct'],
 ['raptor_rolling',{scalar:true},'scalar'],
 ['raptor_blur',{},'prefix']
];
for(const [name,options,kind] of variants){
  const {code,...checked}=compile(source,{...options,name});
  assert(checked.ok);
  const c=checked.certificate;
  assert.equal(c.schedule.kind,kind);
  assert.equal(c.sourceReads,kind==='direct'?2951026356:549376);
  assert.equal(c.scratchBytes,kind==='direct'?0:1024);
  if(kind==='prefix') assert.deepEqual(checked,archived);
  fs.writeFileSync(join(dir,name+'.c'),code,{flag:'wx'});
}
for(const [oldText,newText,why] of [
 ['range(474)','range(473)','Coverage'],['range(127)','range(128)','Shape'],
 ['/ 16129','/ 0','DivideByZero'],['8064','8065','Normalization'],
 ['8064','4294967295','Overflow'],['y + dy','x + dy','Binding']]){
  const rejected=compile(source.replace(oldText,newText));
  assert.equal(rejected.ok,false);
  assert.equal(rejected.code,why);
}
console.log('Certificate matches the archived record. Six invalid sources rejected.');
