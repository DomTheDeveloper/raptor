'use strict';
// Only the compiler host can opt into trusted local packages. Nothing in a
// source file, build receipt, working directory or environment selects code.
const fs=require('node:fs'),path=require('node:path');
const root=path.resolve(__dirname,'../../plugins');
let selected=Object.freeze([]),hooks=Object.freeze([]),locked=false;
function enable(names){
 if(locked)throw Error('Select compiler plugins once, before loading Raptor.');
 if(!Array.isArray(names)||names.some(n=>typeof n!=='string'||!/^[a-z][a-z0-9_-]*$/.test(n)))
  throw Error('Expected a compiler plugin name, not a path.');
 if(new Set(names).size!==names.length)throw Error('Repeated compiler plugin.');
 const entries=names.map(name=>{
  const file=path.join(root,name,'index.js');
  if(!fs.existsSync(file)||!fs.statSync(file).isFile()||fs.realpathSync(file)!==file)
   throw Error('Unknown compiler plugin '+name+'.');
  return file;
 });
 const loaded=entries.map(file=>Object.freeze(require(file)));
 selected=Object.freeze([...names]);
 hooks=Object.freeze(loaded);
 locked=true;
}
function active(){locked=true;return hooks}
function names(){return selected}
function flags(){return selected.flatMap(name=>['--plugin',name])}
function commandLine(){
 const list=[];
 let i=2;
 while(process.argv[i]==='--plugin'){
  list.push(process.argv[i+1]);
  i+=2;
 }
 if(!list.length)return;
 try{enable(list)}
 catch(e){console.error('PluginError — '+e.message);process.exit(2)}
 process.argv.splice(2,i-2);
}
module.exports={enable,active,names,flags,commandLine};
