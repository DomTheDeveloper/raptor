/* Performance contracts belong to the source function, before higher-order
   specialization. Keep the original rows for all other declarations. */
'use strict';
const rules=new Set(['single_pass','constant_space','no_recursion','no_division','no_copy','no_alloc']);
const modifiers=new Set(['halt','nohalt','mayhalt','somehalt','splithalt','finite','forever','open']);
const isImport=t=>t[0]==='from'&&t[1]==='perf';
const isRule=t=>t[0]==='@'&&rules.has(t[1]);

function prepare(rows,fail){
 const contracts=new Map();
 if(!rows.some(({tok})=>isImport(tok)||isRule(tok)))return null;
 const imported=new Set(),out=[];
 let pending,previous;
 for(const row of rows){
  const {line,indent,tok:t}=row;
  if(isImport(t)){
   if(indent)fail('Syntax',line,'Import performance rules at module level.');
   if(previous?.[0]==='@')fail('Syntax',line,'Import performance rules before decorating a function.');
   if(t[2]!=='import'||t.length<4||t.length%2!==0)
    fail('Syntax',line,'Use from perf import single_pass, no_copy.');
   for(let i=3;i<t.length;i+=2){
    if(i>3&&t[i-1]!==',')fail('Syntax',line,'Separate performance rules with commas.');
    const rule=t[i];
    if(!rules.has(rule))fail('Import',line,'Unknown performance rule '+rule+'.');
    if(imported.has(rule))fail('Duplicate',line,rule+' is already imported.');
    imported.add(rule);
   }
  }else if(isRule(t)){
   const rule=t[1];
   if(indent||t.length!==2)fail('Syntax',line,'Put @'+rule+' on its own line above a top-level function.');
   if(!imported.has(rule))fail('Import',line,'Write from perf import '+rule+' before using @'+rule+'.');
   pending??={line,rules:[]};
   if(pending.rules.includes(rule))fail('Duplicate',line,'Repeated performance rule '+rule+'.');
   pending.rules.push(rule);
  }else{
   // Erasing an import must not join two indented blocks.
   if(indent&&previous&&isImport(previous))fail('Syntax',line,'Expected a top-level declaration after the import.');
   if(pending&&!(t[0]==='@'&&!indent&&['pure','effects'].includes(t[1]))){
    let i=t[0]==='pure'?1:0;
    if(modifiers.has(t[i]))i++;
    const name=t[i+1];
    if(indent||t[i]!=='def'||!name||!/^[_a-zA-Z]\w*$/.test(name)||t[i+2]!=='('||
       !t.includes(')')||t.at(-1)!==':'||t.slice(-3).join(' ')==='-> type :')
     fail('Syntax',pending.line,'Put performance rules directly above a runtime function.');
    if(contracts.has(name))fail('Duplicate',line,'Repeated performance contract on '+name+'.');
    contracts.set(name,pending);
    pending=undefined;
   }
   out.push(row);
  }
  previous=t;
 }
 if(pending)fail('Syntax',pending.line,'Expected a function after the performance rules.');
 if(!out.length)fail('Syntax',rows.at(-1).line,'Write at least one function.');
 return {rows:out,contracts};
}
module.exports={prepare};
