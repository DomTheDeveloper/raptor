'use strict';
// A complete finite behavior table for the two external code generators.
// Values are indexed by the original storage bytes, even for signed input.
const fs=require('node:fs'),R=require('./engine'),F=require('./freeze');
function table(src){
  const program=R.compile(src,{identities:false}),f=program[0];
  if(program.length!==1||f.params.length!==2||f.params.some(p=>
     !['u8','i8'].includes(p.declaration)||p.nonzero||p.changed||p.out))
    throw Error('Expected two full-domain u8 or i8 input parameters');
  const decode=(p,n)=>p.declaration==='i8'?BigInt.asIntN(8,BigInt(n)):BigInt(n);
  const inputs=Array.from({length:65536},(_,i)=>[decode(f.params[0],i>>8),decode(f.params[1],i&255)]);
  const r=F.evaluate(f,inputs,32000000);
  if(!r||r.values.some(v=>v< -32768n||v>65535n))
    throw Error('Expected total, pure scalar code within 32 million steps and results in [-32768,65535]');
  return {inputs:f.params.map(p=>p.declaration),steps:r.steps,values:r.values.map(Number)};
}
module.exports=table;
if(require.main===module){
  try{console.log(JSON.stringify(table(fs.readFileSync(process.argv[2],'utf8'))))}
  catch(e){console.error(e.message||'Could not check source');process.exitCode=1}
}
