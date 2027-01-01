'use strict';

// A field stores its distance from the lower endpoint. The largest offset
// determines the width, including zero bits for a constant field.
function layout(records,name){
 const fields=[],active=new Set();
 let bits=0;
 function visit(type,prefix){
  const record=records.get(type);
  if(!record)throw Object.assign(new Error('Unknown object '+type+'.'),{diagnostic:true,ok:false,code:'Name',line:0});
  if(active.has(type))throw new Error('Recursive object '+type+' has no finite layout.');
  active.add(type);
  for(const field of record.fields){
   const path=prefix+field.name;
   function unsupported(reason){
    throw Object.assign(new Error('Cannot pack '+name+'.'+path+'. '+reason),
     {diagnostic:true,ok:false,code:'Unsupported',line:field.line??record.line});
   }
   if(field.record){
    if(field.type!==field.record)unsupported('Arrays of objects are unsupported.');
    visit(field.record,path+'.');
    continue;
   }
   const array=/^int\[\d+\]$/.test(field.type);
   if(array&&(!Number.isSafeInteger(field.exact)||field.exact<1))
    unsupported('An array needs a fixed length.');
   if(!array&&field.type!=='int')unsupported('Expected a bounded integer or a nested object, found '+field.type+'.');
   const scalar=array?field.cells:field;
   const domain=scalar?.domain??(scalar?.bool?[0n,1n]:null);
   if(!domain)unsupported('An unbounded integer needs a finite range.');
   const [lo,hi]=domain;
   if(typeof lo!=='bigint'||typeof hi!=='bigint'||lo>hi)unsupported('Expected a nonempty finite integer range.');
   if(scalar.nonzero&&lo<=0n&&hi>=0n)unsupported('The nonzero values must form one interval.');
   const width=hi===lo?0:(hi-lo).toString(2).length;
   for(let i=0;i<(array?field.exact:1);i++){
    fields.push({name:array?path+'['+i+']':path,lo,hi,bits:width});
    bits+=width;
   }
  }
  active.delete(type);
 }
 visit(name,'');
 // Declaration order runs from most significant to least significant.
 let shift=bits;
 for(const field of fields)field.shift=shift-=field.bits;
 return {name,bits,fields};
}

function integer(value){
 if(typeof value==='bigint')return value;
 if(Number.isSafeInteger(value)||typeof value==='string'&&/^[+-]?\d+$/.test(value))return BigInt(value);
 throw new TypeError('Expected an exact integer.');
}

// Reference operations use the same flat argument order as records.js.
layout.pack=function(plan,values){
 if(!Array.isArray(values)||values.length!==plan.fields.length)
  throw new RangeError(plan.name+' needs '+plan.fields.length+' field values.');
 let word=0n;
 for(const [i,field] of plan.fields.entries()){
  const value=integer(values[i]);
  if(value<field.lo||value>field.hi)
   throw new RangeError(plan.name+'.'+field.name+' must be in '+field.lo+'..'+field.hi+'.');
  word|=(value-field.lo)<<BigInt(field.shift);
 }
 return word;
};

layout.unpack=function(plan,word){
 word=integer(word);
 if(word<0n||word>>BigInt(plan.bits))throw new RangeError('Expected an unsigned '+plan.bits+'-bit word.');
 return plan.fields.map(field=>{
  const value=field.lo+BigInt.asUintN(field.bits,word>>BigInt(field.shift));
  // Non-power-of-two intervals leave spare codes. Never alias them to a value.
  if(value>field.hi)throw new RangeError('Invalid encoding for '+plan.name+'.'+field.name+'.');
  return value;
 });
};

module.exports=layout;

if(require.main===module){
 try{
  const [file,name]=process.argv.slice(2);
  if(!file)throw Error('Use node certified/src/layout.js SOURCE [OBJECT].');
  const source=require('./bring')(require('node:fs').readFileSync(file,'utf8'),file);
  const records=require('./engine').compile(source).records;
  const results=(name?[name]:[...records.keys()]).map(t=>{
   try{
    const p=layout(records,t);
    return {...p,bytes:Math.ceil(p.bits/8)};
   }catch(error){
    if(name||!error.diagnostic)throw error;
    return {name:t,unsupported:error.message};
   }
  });
  console.log(JSON.stringify(results,(_,v)=>typeof v==='bigint'?String(v):v,2));
 }catch(error){
  console.error((error.line?'Line '+error.line+' — ':'')+error.message);
  process.exitCode=1;
 }
}
