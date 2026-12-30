'use strict';
const R=require('../src/errors'),items=require('./catalog.json'),ids=new Set(),tags=new Set();
let bad=0;
for(const c of items){
 const before=R.check(c.bad),after=R.check(c.good),lines=[];
 const answer=R.run(c.good,c.args,{writeLine:s=>lines.push(s),files:new Map(Object.entries(c.files||{})),fuel:1000});
 const actual=answer.ok?(lines.length?lines.join('\n'):String(answer.value)):'!'+answer.code;
 if(ids.has(c.id)||!c.tag.endsWith('Error')||before.code!==c.tag||!after.ok||actual!==c.output){
  console.log(c.id,c.tag,before.code,before.message,after.code,actual,c.output);bad++;
 }
 ids.add(c.id); tags.add(c.tag);
}
if(bad)throw Error(bad+' mismatches.');
console.log('PASS '+items.length+' rejected examples and executable fixes. '+tags.size+' distinct public Error names.');
