'use strict';
const fs=require('node:fs');
// Only a host-supplied alias can select a file. Source data is never a path.
module.exports=function grant(spec){
 const entries=JSON.parse(spec||'{}');
 if(!entries||Array.isArray(entries)||typeof entries!=='object'||
    !Object.values(entries).every(p=>typeof p==='string'))throw Error('Supply a JSON object mapping names to file paths.');
 const paths=new Map(Object.entries(entries));
 const fail=code=>{throw Object.assign(new Error(code),{code})};
 return function loadFile(name,maxBytes){
  if(!paths.has(name))fail('ENOENT');
  const fd=fs.openSync(paths.get(name),fs.constants.O_RDONLY|fs.constants.O_NONBLOCK);
  try{
   const st=fs.fstatSync(fd);
   if(!st.isFile())fail('EIO');
   if(st.size>maxBytes)fail('EFBIG');
   const buf=Buffer.alloc(maxBytes+1);
   let n=0;
   while(n<buf.length){
    const k=fs.readSync(fd,buf,n,buf.length-n,null);
    if(!k)break;
    n+=k;
   }
   if(n>maxBytes)fail('EFBIG');
   return buf.subarray(0,n);
  }finally{fs.closeSync(fd)}
 };
};
