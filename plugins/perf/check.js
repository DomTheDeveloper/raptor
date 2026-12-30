/* Structural bounds on Raptor operations. Check after expression and iterator
   lowering and again after the VM optimizer, before native codegen.
   A scalar occupies one abstract slot regardless of its integer magnitude.
   No assumption about GMP, host allocation or CPU instructions follows. */
'use strict';
const safeCalls=new Set(['len','min','max','bits','sbits','error']);
const recursionRules=new Set(['no_recursion','constant_space','single_pass']);
const material=new Set(['no_alloc','no_copy','constant_space','single_pass']);
const simple=new Set(['num','name','index','binary','logic','prop','return','set','put','let','var',
 'for','if','while','forever','require','ensure','assert','call','array','vec','match','print','recur']);
const label=f=>f.sourceName||f.name;

function check(fns,fail){
 const byName=new Map(fns.map(f=>[f.name,f]));
 for(const root of fns){
  if(!root.performance)continue;
  for(const rule of root.performance.rules){
   const stack=[],memo=new Map();
   const refuse=(at,why)=>{
    const route=stack.map(label).join(' -> ');
    fail('Performance',at?.line||root.line,'@'+rule+' on '+label(root)+' cannot be established. '+why+
     (stack.length>1?' Call path '+route+'.':''));
   };
   function visit(f,at){
    if(stack.includes(f)){
     if(recursionRules.has(rule))refuse(at,'Recursive call to '+label(f)+'.');
     return 0;
    }
    if(memo.has(f))return memo.get(f);
    stack.push(f);
    if(f.partners?.length&&recursionRules.has(rule))refuse(f,'Mutually recursive functions.');
    if(material.has(rule)){
     if(f.gives||f.result||f.record||f.params.some(p=>p.record||p.grid||p.type?.startsWith('text')))
      refuse(f,'Only scalar results and ordinary integer buffers are supported.');
     if(f.params.some(p=>p.changed))
      refuse(f,'Writing a borrowed buffer may require a private copy.');
    }
    // A fresh fixed scratch buffer needs storage but cannot be a buffer
    // copy if there is no other buffer to read from.
    let hasBuffer=f.params.some(p=>p.type?.includes('['));
    // Count a callee's loop at *every* call site. Sequential work adds,
    // mutually exclusive arms take their maximum. Stop on the second scan.
    function plus(a,b,x){
     if(rule==='single_pass'&&a+b>1)refuse(x,'A second or nested traversal is possible.');
     return a+b;
    }
    function walk(x){
     if(!x||typeof x!=='object')return 0;
     if(Array.isArray(x))return x.reduce((n,item)=>plus(n,walk(item),item),0);
     const {k,op}=x;
     let scans=0;
     if(k==='call'){
      const next=byName.get(x.name);
      if(next)scans=visit(next,x);
      else if(rule!=='no_recursion'&&!safeCalls.has(x.name))
       refuse(x,'No performance model for '+x.name+'.');
     }
     if(k==='recur'&&recursionRules.has(rule))refuse(x,'Recursive step.');
     if(rule==='no_division'&&(op==='/'||op==='%'))
      refuse(x,'The body contains division or remainder ('+op+').');
     if(rule==='single_pass'){
      if(k==='while'||k==='forever'||k==='part'||k==='index'||k==='put')
       refuse(x,'Use a forward for-loop without separate indexed accesses.');
      if(k==='for')scans=1;
     }
     if(material.has(rule)){
      if(k==='array'){
       const fixed=Number.isSafeInteger(x.exact)&&!x.grows&&!x.view;
       if(!fixed||!(rule==='constant_space'||rule==='no_copy'&&!hasBuffer))
        refuse(x,'Materializing array '+x.name+' exceeds this contract.');
       hasBuffer=true;
      }
      if(k==='vec'||k==='record'||k==='print')refuse(x,'Cannot bound storage for '+(op||k)+'.');
      if(k&&!simple.has(k))refuse(x,'No storage or traversal model for '+k+'.');
     }
     if(k==='if'){
      const condition=walk(x.e),arms=Math.max(walk(x.yes),walk(x.no));
      return plus(condition,arms,x);
     }
     if(k==='match')return plus(walk(x.e),Math.max(0,...x.arms.map(a=>walk(a.body))),x);
     for(const [key,child] of Object.entries(x)){
      // Index metadata repeats the expression already present in x.index.
      if(key==='tells'||k==='put'&&key==='at')continue;
      scans=plus(scans,walk(child),x);
     }
     return scans;
    }
    const result=walk(f.body);
    stack.pop();
    memo.set(f,result);
    return result;
   }
   visit(root,root);
  }
 }
}
module.exports=check;
