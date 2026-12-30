'use strict';
// Source-level execution of checked computational kernels. Never route
// debugger commands into the program's input stream.
const fs=require('node:fs'),R=require('./engine'),VM=require('./vm');
const [file,json,budget,mode]=process.argv.slice(2);
const limit=Number(budget);
let stepping=mode==='step',quit=false,left=limit;
function next(){
  const b=Buffer.alloc(1);
  let choice='';
  do{
    if(!fs.readSync(0,b,0,1,null))return 'q';
    if(!choice)choice=b.toString();
  }while(b[0]!==10);
  return choice;
}
try{
  if(!Number.isSafeInteger(limit)||limit<1)throw Error('Expected a positive statement limit');
  const src=fs.readFileSync(file,'utf8'),lines=src.split(/\r?\n/);
  const program=R.compile(src,{identities:false});
  if(program.some(f=>f.externalIO))throw Error('Source stepping is limited to computational kernels');
  const r=VM.execute(program,VM.readArgs(json),{
    perceus:false,fuel:limit,trip:()=>left<1,
    statement(s,fn,env){
      if(--left<0)throw Error('limit');
      if(!s.line||s.k.startsWith('rc'))return;
      const vars=[];
      for(const [name,cell] of env){
        if(typeof cell.value==='bigint')vars.push(name+'='+cell.value);
        else if(cell.value?.length!=null)vars.push(name+'['+cell.value.length+']');
      }
      console.error(fn.name+' '+s.line+'  '+(lines[s.line-1]||'').trim()+'  '+vars.join(' '));
      if(stepping){
        const command=next();
        if(command==='q'){quit=true;throw Error('quit')}
        if(command==='c')stepping=false;
      }
    },writeLine:t=>console.log(t),writeInt:t=>{console.log(String(t));return true}
  });
  if(!quit){
    if(left<0)throw Error('Statement limit reached');
    if(!r.ok)throw Error(r.code+' at line '+r.line+' — '+r.message);
    if(!program.at(-1).unit)console.log(String(r.value));
  }
}catch(e){console.error(e.diagnostic?.message||e.message||String(e));process.exitCode=1}
