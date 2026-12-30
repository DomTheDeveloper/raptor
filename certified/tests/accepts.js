'use strict';
// Every example in ACCEPTS.md must be accepted and give the expected answer.
const fs=require('fs'),R=require('../src/errors');
const blocks=[...fs.readFileSync(__dirname+'/../ACCEPTS.md','utf8').matchAll(/```raptor\n([\s\S]*?)```/g)].map(m=>m[1]);
const runs=[[[[4,7,9],9],2],[[1,9],105],[[[1,5,3],[2,9,-1]],40],[[[1,3,5],4],2],[[100],823322219501],[[[1,2,2,9]],4],[[[1,2,0,4,4]],5],[[],1023],[[[1,65,129,1,2,3,66,1,65,129,1,2,3,66,1,65,129,1,2,3]],6],[[[0,1,0,0,0,0,0,0,1,0,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],0],4],[[[9,8,7,6,5,4,3,2,1,0,9,8,7,6,5,4,3,2,1,0]],5],[[90],2880067194370816120n],[[[3,8]],8]];
if(blocks.length!==runs.length)throw Error('Expected '+runs.length+' examples.');
blocks.forEach((src,i)=>{
 const [args,want]=runs[i],r=R.check(src).ok?R.run(src,args):R.check(src);
 if(!r.ok||r.value!==BigInt(want))throw Error(src+'\n'+(r.ok?r.value:r.code+' '+r.message));
});
const loop=blocks[3].replace('mid + 1','mid');
if(R.check(loop).code!=='UnboundedError')throw Error('The endless search was accepted.');
if(R.check(loop.replace('halt def','def')).code!=='UnboundedError')throw Error('A plain def requires a halting proof.');
if(R.check(loop.replace('halt def','mayhalt def')).mode!=='mayhalt')throw Error('Explicit mayhalt should allow an unproved loop.');
console.log('PASS '+blocks.length+' documented programs and one refused claim.');
