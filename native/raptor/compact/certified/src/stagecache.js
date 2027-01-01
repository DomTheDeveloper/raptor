'use strict';
// Disposable entries in core/cache.py's private, versioned directory. Only
// the compiler host chooses this path. Checksums detect damage, not forgery
// by the owner. V8 preserves Map keys, Set, BigInt, shared nodes and cycles.
const fs=require('node:fs'),path=require('node:path'),v8=require('node:v8');
const {createHash,randomBytes}=require('node:crypto');
const maximum=128*1024*1024;
const hash=data=>createHash('sha256').update(data).digest('hex');
const header=(layer,key,body)=>Buffer.from('raptor-layers-v1 '+layer+' '+key+' '+hash(body)+'\n');
const trusted=info=>info.uid===process.getuid()&&!(info.mode&0o022);
const regular=info=>info.isFile()&&info.nlink===1&&trusted(info);

function directory(dir,depth=0){
 // Check each component before creating descendants. The cache home,
 // version and layer directories must all be private to this user.
 const parent=path.dirname(dir);
 if(dir===parent)return depth>=3;
 if(!directory(parent,depth+1))return false;
 let info=fs.lstatSync(dir,{throwIfNoEntry:false});
 if(!info){
  try{fs.mkdirSync(dir,{mode:0o700})}catch(e){if(e.code!=='EEXIST')throw e}
  info=fs.lstatSync(dir);
 }
 return info.isDirectory()&&(depth>=3||trusted(info));
}

function read(file,layer,key){
 const fd=fs.openSync(file,fs.constants.O_RDONLY|fs.constants.O_NOFOLLOW|fs.constants.O_NONBLOCK);
 let data;
 try{
  const info=fs.fstatSync(fd);
  if(!regular(info)||info.size<=0||info.size>maximum)return;
  data=Buffer.allocUnsafe(info.size);
  if(fs.readSync(fd,data)!==info.size)return;
 }finally{fs.closeSync(fd)}
 const start=data.indexOf(10)+1;
 if(!start)return;
 const body=data.subarray(start);
 if(!data.subarray(0,start).equals(header(layer,key,body)))return;
 const [id,value]=v8.deserialize(body);
 if(id!==key||!Array.isArray(value)||!value.length)return;
 if(layer==='source'){
  if(value.every(r=>Array.isArray(r.tok)&&Number.isInteger(r.line)&&Number.isInteger(r.indent)))return value;
 }else if(value.records instanceof Map&&value.every(f=>typeof f.name==='string'&&Array.isArray(f.params)&&
     Array.isArray(f.body)&&(layer==='types'||Array.isArray(f.proofs))))return value;
}

// V8 rejects functions, but silently drops accessors, hidden fields and
// prototypes. If a compiler extension supplies any such state, recompute.
function plain(value,seen=new Set()){
 if(value===null||typeof value!=='object'||seen.has(value))return true;
 seen.add(value);
 const proto=Object.getPrototypeOf(value),keys=Reflect.ownKeys(value);
 if(proto===Map.prototype||proto===Set.prototype){
  if(keys.length)return false;
  for(const item of value)if(!plain(item,seen))return false;
  return true;
 }
 if(proto!==Object.prototype&&proto!==Array.prototype)return false;
 for(const key of keys){
  if(key==='length'&&Array.isArray(value))continue;
  const d=Object.getOwnPropertyDescriptor(value,key);
  if(typeof key!=='string'||!d.enumerable||!d.writable||!d.configurable||!plain(d.value,seen))return false;
 }
 return true;
}

function write(file,layer,key,value){
 const old=fs.lstatSync(file,{throwIfNoEntry:false});
 if((old&&!regular(old))||!plain(value))return;
 const body=v8.serialize([key,value]),head=header(layer,key,body);
 if(head.length+body.length>maximum)return;
 const tmp=path.join(path.dirname(file),'.'+randomBytes(16).toString('hex'));
 const fd=fs.openSync(tmp,'wx',0o600);
 try{
  try{fs.writeFileSync(fd,head);fs.writeFileSync(fd,body)}
  finally{fs.closeSync(fd)}
  fs.renameSync(tmp,file);
 }catch(e){fs.unlinkSync(tmp);throw e}
}

module.exports=function stageCache({root,namespace}){
 if(typeof root!=='string'||!path.isAbsolute(root)||path.resolve(root)!==root||
    typeof namespace!=='string'||!/^[a-f0-9]{64}$/.test(namespace))return null;
 const stats={source:{hits:0,misses:0},types:{hits:0,misses:0},safety:{hits:0,misses:0}};
 const plugins=require('./plugins.js').names();
 function memo(layer,input,compute){
  let file,key;
  try{
   key=hash(JSON.stringify([1,layer,namespace,process.versions.v8,plugins,input]));
   const dir=path.join(root,layer);
   if(directory(dir)){
    file=path.join(dir,key+'.bin');
    const value=read(file,layer,key);
    if(value!==undefined){stats[layer].hits++;return value}
   }
  }catch{} // Missing, incompatible, damaged or unavailable cache.
  stats[layer].misses++;
  const value=compute(); // Never suppress diagnostics or persist a refusal.
  if(file)try{write(file,layer,key,value)}catch{} // Unsupported graphs and I/O errors are misses.
  return value;
 }
 return {stats,memo};
};

// The in-process emitter snapshot uses the same graph eligibility check.
module.exports.plain=plain;
