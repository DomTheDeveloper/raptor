"""Bundle the complete default Compact source checker. No user sources are embedded."""
from pathlib import Path
import re,json
src=Path('../compact/certified/src')
text={}
def add(p):
 if p in text:return
 data=(src/p).read_text()
 text[p]=data
 for q in re.findall(r'''require\(['"]\./([\w.-]+)['"]\)''',data):
    if q!='stagecache.js':add(q if q.endswith('.js')else q+'.js')
add('errors.js')
add('nativepack.js')
with open('validate.js','w') as f:
 print('const files='+json.dumps({'./'+p.name:p.read_text() for p in sorted(src.glob('*.rap'),reverse=True)})+';',file=f)
 print(r"""
function structuredClone(value,seen=new Map()){
 if(value===null||typeof value!=='object')return value;
 if(seen.has(value))return seen.get(value);
 const clone=Array.isArray(value)?[]:value instanceof Set?new Set():value instanceof Map?new Map():{};
 seen.set(value,clone);
 if(value instanceof Set){for(let v of value)clone.add(structuredClone(v,seen));}
 else if(value instanceof Map){for(let [k,v] of value)clone.set(structuredClone(k,seen),structuredClone(v,seen));}
 else {if(!Array.isArray(value)&&Object.getPrototypeOf(value)!==Object.prototype&&Object.getPrototypeOf(value)!==null)throw Error('unsupported clone');
 for(let k of Object.keys(value))Object.defineProperty(clone,k,{enumerable:true,configurable:true,writable:true,value:structuredClone(value[k],seen)});}
 return clone;
}
class TextEncoder {encode(s){return Uint8Array.from(unescape(encodeURIComponent(String(s))),c=>c.charCodeAt(0))}}
class TextDecoder {decode(b){return decodeURIComponent(Array.from(b,c=>'%'+c.toString(16).padStart(2,'0')).join(''))}}
const process=Object.freeze({env:Object.freeze({})});
const native=new Map([
 ['node:fs',{readFileSync(k){if(!(k in files))throw Error('unknown resource '+k);return files[k]}}],
 ['node:path',{resolve:(...p)=>p.join('/')}]
]);
function require(k){
 if(native.has(k)) return native.get(k);
 if(!k.startsWith('./'))throw Error('unknown host import: '+k);
 if(!k.endsWith('.js'))k+='.js';
 if(native.has(k))return native.get(k);
 if(!Object.hasOwn(units,k))throw Error('unknown module: '+k);
 const m={exports:{}};
 native.set(k,m.exports);units[k](m,m.exports,require,'.');native.set(k,m.exports);
 return m.exports;
}
require.resolve=p=>p;
const units={
""",file=f)
 for k,s in sorted(text.items()): print(json.dumps('./'+k)+':function(module,exports,require,__dirname){\n'+s+'\n},',file=f)
 print(r"""};
(function(src,operation,input){
 const R=require('./errors.js');
 // Native admission verifies the original source and every contract.
 // The backend lowers the same immutable byte snapshot after success.
 if(operation===0||operation===3){
    if(!['auto','dense','word','legacy'].includes(input))return 'Expected auto, dense, word or legacy for RAPTOR_PACK';
    let graph;
    try{graph=require('./engine.js').compile(src,{nativeAdmission:true})}
    catch(e){if(!e.diagnostic)throw e;return R.tag(e.code)+(e.line?' at line '+e.line:'')+' — '+e.message}
    const plan=input==='legacy'?null:require('./nativepack.js')(graph,input);
    if(operation===3)return '='+JSON.stringify(plan?.report||{mode:'legacy',groups:[]})+'\n';
    return plan?'='+plan.body:'';
 }
 const result=R.check(src);
 const issue=x=>x.code+(x.line?' at line '+x.line:'')+' — '+x.message;
 if(!result.ok)return issue(result);
 if(!operation)return '';
 const {name,mode,claimed,proofs,errors}=result;
 const stringify=x=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?v.toString():v);
 if(operation===1)return '='+stringify({name,mode,claimed:claimed??null,proofs,errors})+'\n';
 if(mode==='nohalt')return 'NoHaltError — This program is proved nonterminating. Use check to inspect it.';
 let args;
 try{args=R.readArgs(input)}catch(e){return 'ArgumentError — '+e.message}
 let out='';
 function line(x){
    if(out.length+String(x).length>1048576)throw Error('Output limit');
    out+=String(x)+'\n';
    return true;
 }
 const answer=R.run(src,args,{fuel:100000,writeLine:line,writeInt:line});
 if(!answer.ok)return issue(answer);
 if(answer.value!==undefined)line(Array.isArray(answer.value)?stringify(answer.value):answer.value);
 if(out.includes('\0'))return 'OutputError — NUL byte in text output';
 return '='+out;
})""",file=f)
