/* Compile the standard declarations with the same evaluator as user types.
   A Rust import selects a policy separately from these integer bounds. */
const RaptorFoundation=(()=>{
'use strict';
const node=typeof module!=='undefined'&&module.exports;
// A browser bundle can inline the same .rap source before this script.
if(!node&&typeof RaptorFoundationSource==='undefined')return null;
const source=node?require('node:fs').readFileSync(require.resolve('./foundation.rap'),'utf8'):RaptorFoundationSource;
let types;
const ranges=new Map();
function load(compile){
 if(types)return types;
 const definitions=compile(source);
 for(const [name,value] of definitions){
  const fixed=/^([US])Int(\d+)$/.exec(name);
  const scalar=fixed?(fixed[1]==='U'?'u':'i')+fixed[2]:name==='USize'?'usize':name==='ISize'?'isize':null;
  if(!scalar)continue;
  if(!value.domain||value.policy)throw Error('Expected a bounded integer for '+name+'.');
  ranges.set(scalar,value.domain);
 }
 types=definitions;
 return types;
}
function range(name){
 // Reading Rust constants can precede the first call to the parser.
 if(!types&&node)require('./engine.js').createTypes();
 const bounds=ranges.get(name);
 if(!bounds)throw Error('Missing integer declaration for '+name+'.');
 return [...bounds];
}
return {source,load,range};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=RaptorFoundation;
