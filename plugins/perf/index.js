'use strict';
const {prepare}=require('./syntax');
const check=require('./check');

// A single source annotation may cover several higher-order specializations.
function inferred(fns,{contracts},fail){
 const matched=new Set();
 for(const fn of fns){
  const name=fn.sourceName||fn.name;
  if(contracts.has(name)){
   fn.performance=contracts.get(name);
   matched.add(name);
  }
 }
 for(const [name,c] of contracts)if(!matched.has(name))
  fail('Performance',c.line,'No concrete function to check for '+name+'.');
}

function ordered(fns,{contracts},fail){
 for(const [name,c] of contracts)if(!fns.some(f=>(f.sourceName||f.name)===name))
  fail('Performance',c.line,'Cannot check a fully inlined list helper. Put the contract on its caller.');
}

function lowered(fns,{contracts},fail){
 if(contracts.size)check(fns,fail);
}

// A rewrite may introduce a new operation, for example a division in
// a closed-form sum. Issue proof text only after this second check.
function optimized(fns,fail){
 if(!fns.some(f=>f.performance))return;
 check(fns,fail);
 for(const fn of fns)if(fn.performance)
  fn.proofs.push('Performance · Checked '+fn.performance.rules.join(', ')+' on lowered Raptor operations.');
}

module.exports={prepare,inferred,ordered,lowered,optimized};
