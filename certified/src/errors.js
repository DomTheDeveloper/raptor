/* Stable public error names, independent of internal compiler pass tags. */
const Errors=(()=>{
'use strict';
const R=typeof module!=='undefined'&&module.exports?require('./engine.js'):Raptor;
const tag=code=>code.endsWith('Error')?code:code+'Error';
function describe(r){
 if(!r.ok)return {...r,code:tag(r.code)};
 return r.errors?{...r,errors:r.errors.map(tag)}:r;
}
const check=(s,o)=>describe(R.check(s,o));
const certify=(s,options)=>describe(R.certify(s,options));
const run=(s,args,opts={})=>describe(R.run(s,args,{...opts,hideUnit:true}));
return {check,run,certify,readArgs:R.readArgs,tag,describe};
})();
if(typeof module!=='undefined')module.exports=Errors;
