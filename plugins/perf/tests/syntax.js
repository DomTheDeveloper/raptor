'use strict';
require('../../../certified/src/plugins').enable(['perf']);
const assert=require('node:assert/strict');
const {prepare}=require('..');
const effects=require('../../../certified/src/effectcheck');
const R=require('../../../certified/src/errors');
const bring=require('../../../certified/src/bring');

const fail=(code,line,message)=>{throw Object.assign(Error(message),{code,line})};
const row=(line,...tok)=>({line,tok,indent:0});
const rules=['single_pass','constant_space','no_recursion','no_division','no_copy','no_alloc'];
const imports=row(1,'from','perf','import',...rules.flatMap((r,i)=>i?[',',r]:[r]));
const rust=row(2,'from','rust','import','u8');
const pure=row(6,'@','pure');
const fn=row(12,'halt','def','f','(','x',')',':');
const body={line:13,tok:['return','x'],indent:1};
const next=row(15,'def','g','(','y',')',':');
const rows=[imports,rust,row(4,'@',rules[0]),pure,...rules.slice(1).map((r,i)=>row(i+7,'@',r)),
            fn,body,row(14,'@','no_copy'),next,{line:16,tok:['return','y'],indent:1}];
const result=prepare(rows,fail);
assert.deepEqual([...result.contracts],[['f',{line:4,rules}],['g',{line:14,rules:['no_copy']}]]);
assert.deepEqual(result.rows,[rust,pure,fn,body,next,rows.at(-1)]);
assert.equal(result.rows[2],fn);
assert.deepEqual(effects.prepare(result.rows,fail).contracts.get('f'),{line:6,allow:new Set()});
const ordinary=[rust,pure,fn,body];
assert.equal(prepare(ordinary,fail),null);
assert.throws(()=>prepare([row(6,'@','no_copy'),fn,body],fail),{code:'Import',line:6});
for(const modifier of ['halt','nohalt','mayhalt','somehalt','splithalt','finite','forever','open']){
 const head=row(5,'pure',modifier,'def','f','(','x',')',':');
 const p=prepare([imports,row(3,'@','no_division'),head,body],fail);
 assert.deepEqual(p.contracts.get('f'),{line:3,rules:['no_division']});
 assert.equal(p.rows[0],head);
}

const use='from perf import no_division\n';
const identity='def f(x):\n    return x';
const mark='@no_division\n';
const prefix=use+mark;
for(const decl of [mark+'@pure\nhalt ', '@pure\n'+mark, mark+'@effects()\n','@effects()\n'+mark,mark+'pure ',mark+'pure halt ']){
 const source=use+decl+identity;
 const r=R.check(source);
 assert.ok(r.ok,source+'\n'+r.message);
 assert.deepEqual(r.effects,{allowed:[],inferred:[]});
 assert.deepEqual(R.run(source,[7]),{ok:true,value:7n});
}
const mixed='from rust import u8\n'+use+'# preserve source lines\n'+mark+'pure def f(x: u8):\n    return x';
assert.equal(bring(mixed,'unused.rap'),mixed);
assert.deepEqual(R.run(mixed,[37]),{ok:true,value:37n});
const stacked=use+'from perf import no_recursion\n@no_recursion\n'+mark+'pure '+identity;
assert.deepEqual(R.run(stacked,[42]),{ok:true,value:42n});
const writer=prefix+'@effects(write)\ndef f(x):\n    print(x)\n    return x';
assert.deepEqual(R.check(writer).effects,{allowed:['write'],inferred:['write']});
assert.equal(R.check(use+identity).ok,true);
assert.equal(R.check('def no_copy(no_alloc):\n    return no_alloc').ok,true);

function rejects(source,code,line){
 const r=R.check(source);
 assert.deepEqual([r.code,r.line],[code+'Error',line],source+'\n'+r.message);
}
for(const bad of ['from perf','from perf import','from perf import no_copy,','from perf import no_copy no_alloc','from perf import no_copy as other'])
 rejects(bad+'\n'+identity,'Syntax',1);
rejects('from perf import typo\n'+identity,'Import',1);
rejects('from perf import no_alloc, no_alloc\n'+identity,'Duplicate',1);
rejects(use+use+identity,'Duplicate',2);
rejects(use+'@single_pass\n'+identity,'Import',2);
rejects(prefix+'@pure\n'+mark+identity,'Duplicate',4);
rejects(prefix+identity+'\n'+mark+identity,'Duplicate',6);
rejects(use+'@no_division()\n'+identity,'Syntax',2);
rejects(use+'@no_division def f(x):\n    return x','Syntax',2);
rejects(use+'    @no_division\n'+identity,'Syntax',2);
rejects(use+'    from perf import no_copy\n'+identity,'Syntax',2);
rejects('@pure\n'+use+identity,'Syntax',2);
rejects(prefix+'from perf import no_alloc\n'+identity,'Syntax',3);
rejects(use,'Syntax',1);
for(const bad of ['','@pure','type T = int','def F(t: type) -> type:\n    return t','object P:\n    x: int','    def f(x):\n        return x'])
 rejects(prefix+bad,'Syntax',2);
rejects(prefix+'@pure\ndef f(x):\n    print(x)\n    return x','Effects',5);
console.log('PASS performance imports, stacked annotations, source locations and syntax diagnostics');
