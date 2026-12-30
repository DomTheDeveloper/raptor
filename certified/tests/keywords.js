'use strict';
// node keywords.js [--src DIR]. The five halting keywords: what each one accepts, refuses, compiles to and promises.
const fs=require('fs'),os=require('os'),path=require('path'),cp=require('child_process'),at=process.argv.indexOf('--src');
const src=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),R=require(src+'/errors.js'),H=require(src+'/halt.js'),emit=require(src+'/emit.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
const def=(k,params,...body)=>k+'def f('+params+') -> int:\n'+body.map(s=>'    '+s+'\n').join('');
const down=(test,step)=>['var x: int = n','while '+test+':','    '+step,'return x'];
const collatz=['var x: int = n','while x > 1:','    if x % 2 == 0:','        x = x / 2','    else:','        x = 3 * x + 1','return x'];
const ack=['require m >= 0','require n >= 0','ensure result >= 1','if m == 0:','    return n + 1','if n == 0:','    return f(m - 1, 1)','return f(m - 1, f(m, n - 1))'];
const raw='def g(n: int) -> int:\n    var x: int = n\n    while x != 0:\n        x -= 1\n    return x\n\n',g='mayhalt '+raw,near=raw.replace('x != 0','x > 0');
const serve='nohalt def serve(n: int):\n    print(n)\n    return serve(n + 1)\n\n';
// Program, the claim that is true, and the first line and message of each refusal. A null claim means that nothing is proved.
for(const [head,params,body,truth] of [
 ['','n: int',down('x > 0','x = x - 1'),'halt'],
 ['','n: int',down('x * x < 50','x = x * x + 1'),'halt'],
 ['','n: int',['if n % 2 == 0:','    return n','if n % 3 == 1:','    return f(n + 1)','return f(n / 2)'],'halt'],          // only the halting machine proves it
 ['','n: int',['require n >= 0','if n == 0:','    return 0','if n == 1:','    return 1','return f(n - 1) + f(n - 2)'],'halt'],
 ['','n: int',down('x != 0','x = x - 1'),'splithalt'],
 ['','n: int',['if n == 0:','    return 0','return f(n - 1) + n'],'splithalt'],
 ['','n: int',down('x * x >= 0','x = x + 1'),'nohalt'],
 ['','n: int',['return f(n + 1)'],'nohalt'],
 ['','n: int',['while true:','    print(n)'],'nohalt'],
 ['','n: int',collatz,null],
 ['','m: int, n: int',ack,'halt'],
 ['','m: int, n: int',ack.filter(s=>!s.startsWith('ensure')),'halt'],
 ['','n: int',['if n > 100:','    return n - 10','return f(f(n + 11))'],'halt'],       // McCarthy 91
 ['','n: int',['if n == 0:','    return 0','return f(f(n - 1))'],'splithalt'],
 ['','n: int',['return f(f(n)) + 1'],'nohalt'],
 ['','n: int',['var x: int = 0','while true:','    x += 1','    if x > 5:','        return n'],'halt'],
 ['','n: int',['for i in range(3):','    var y: int = 1','    while y > 0:','        y += i','return 1'],'nohalt'],
 [g,'n: int',['return g(n) + 1'],'splithalt'],
 [g,'n: int',['return g(n - 3) + g(-n)'],'nohalt'],          // no n is both at least 3 and at most 0
 [g,'n: int',['return g(n - 3) + g(n)'],'splithalt'],
 [g,'n: int',['if n >= 0:','    return g(-n - 1)','return g(n)'],'nohalt'],
 [near,'n: int',['return g(n) + 1'],'halt'],
 [g,'n: int',['return g(n)'],'splithalt'],
 [g,'n: int',['if n < 0:','    return 0','return g(n)'],null],
 [serve,'n: int',['return serve(n)'],'nohalt'],
 [serve,'n: int',['if n < 0:','    return 0','return serve(n)'],'splithalt'],
 [serve,'n: int',['if n < 0:','    return serve(-n)','return serve(n)'],'nohalt'],
])for(const k of ['','mayhalt ','halt ','nohalt ','splithalt ','open ','finite ','forever ']){
 const s=head+def(k,params,...body),c=R.check(s),word={'open ':'mayhalt','finite ':'halt','forever ':'nohalt'}[k]||k.trim(),claim=word==='mayhalt'?null:word||'halt';
 ok(c.ok===(!claim||claim===truth),k,s,c.code,c.message);
 ok(emit(s).ok===c.ok,'native',s);
 if(c.ok){
  ok(c.claimed===(word||null),'claimed',c.claimed);
  // A plain def is as fast as the claim whenever the compiler finds the proof alone.
  ok(claim?c.mode===claim:['halt','mayhalt'].includes(c.mode)&&(c.mode==='mayhalt'||truth==='halt'),'mode',c.mode,s);
  // Without a claim the native build still asks for the proof, and leaves the count out if there is one.
  const counts=emit(s).service;ok(counts===(c.mode!=='halt')||!counts&&!claim&&truth==='halt','steps are counted without a proof only',s);
  if(!claim&&c.mode!=='halt')ok(emit(s,undefined,{sure:false}).service,'steps are counted if nobody asks',s);
 }else ok(c.code==={halt:'UnboundedError',nohalt:'NotForeverError',splithalt:'NotDependentError'}[claim]&&c.line>0&&c.message.length>20&&!/undefined|\$/.test(c.message),c.code,c.message);
}
// The two claims with a condition. What is wrong with a false one is said, with inputs that show it.
const hail=collatz.map(l=>l==='while x > 1:'?'while x != 1:':l),up=['var x: int = n','while x != 1:','    if x % 2 == 0:','        x = 3 * x / 2','    else:','        x = 1','return x'];
const two=down('x != 0','x -= 2'),bytes=['var s: int = 0','while s != n:','    match read_byte():','        ok(b):','            if b == 10:','                s += 1','        err(EndOfFileError):','            s += 0','        err(ReadError):','            return s','return s'];
for(const [k,params,when,body,no,head] of [
 ['somehalt','n: int','n >= 0',down('x != 0','x -= 1')],
 ['somehalt','n: int','n == 5000',down('x != 0','x -= 1')],
 ['somehalt','n: int','n > 3 or n == 1',down('x != 0','x -= 1')],
 ['somehalt','n: int','0 <= n <= 9',down('x != 0','x -= 1')],
 ['somehalt','n: int','not n < 0',down('x != 0','x -= 1')],
 ['somehalt','n: int','n >= -1',down('x != 0','x -= 1'),/promise is false.*never halts when n <= -1/],
 ['somehalt','n: int','n < 0',down('x != 0','x -= 1'),/promise is false.*none halts/],
 ['somehalt','n: int','n < 0 and n > 3',down('x != 0','x -= 1'),/No input meets/],
 ['somehalt','n: int','n * n >= 0',down('x > 0','x -= 1'),/Every input meets this condition. Use halt def/],
 ['somehalt','n: int','n >= 5',down('x > 0','x -= 1')],                                                    // true, and it is fine to promise less
 ['somehalt','n: int','n >= 0 and n % 2 == 0',two],
 ['somehalt','n: int','n >= 0',two,/never halts when n is odd/],
 ['somehalt','n: int','n % 2 == 0',two,/never halts when n <= -1/],
 ['somehalt','n: int','n % 2 == 1 or n < 1',two,/promise is false/],
 ['somehalt','n: int','n <= 2',collatz],
 ['somehalt','n: int','n >= 1',collatz,/No proof was found/],
 // Few inputs are left, so each one is run. Of these loops only n > 0 is known to reach 1.
 ['somehalt','n: int','1 <= n <= 60',hail],
 ['somehalt','n: int','n > 0 and n < 60 and n % 3 == 1',hail],
 ['somehalt','n: int','-9 <= n <= 9 and n % 5 == 1',hail],
 ['somehalt','n: int','-9 <= n <= 9 and n % 5 == -1',hail,/promise is false.*-1/],
 ['somehalt','n: int','0 <= n <= 9',hail,/promise is false/],
 ['somehalt','n: int','-9 <= n <= -4',hail,/promise is false/],
 ['somehalt','n: int','n > -1 and 9 >= n',hail,/promise is false/],
 ['somehalt','n: int','n == 27 or n == 0',hail,/promise is false/],
 ['somehalt','n: int','n >= -60 and n <= 0 and n * n >= 0',up,/promise is false.*never halts when n (is|==) 0/],
 ['somehalt','n: int','n >= 0',['if n == 0:','    return 0','return f(n - 1) + n']],                         // the condition is about the first call only
 ['somehalt','n: int','n == 5',['if n == 0:','    return 0','return f(n - 1) + n']],
 ['somehalt','n: int','n >= -1',['if n == 0:','    return 0','return f(n - 1) + n'],/never halts when n <= -1/],
 ['somehalt','a: int, b: int','a <= b',['var x = a','while x != b:','    x += 1','return x']],
 ['somehalt','a: int, b: int','a >= b',['var x = a','while x != b:','    x += 1','return x'],/promise is false/],
 ['somehalt','xs: int[8]','len(xs) == 0',['var i = 0','while i < len(xs):','    if xs[i] > 0:','        i += 1','return i']],
 ['somehalt','n: int','n >= 0',['return g(n) + 1'],undefined,g],
 ['somehalt','n: int','n >= -1',['return g(n) + 1'],/never halts/,g],
 ['somehalt','p: P','p.x >= 0',['var x = p.x','while x != 0:','    x -= 1','return x'],undefined,'record P:\n    x: int\n    y: int\n\n'],
 ['somehalt','p: P','p.y >= 0',['var x = p.x','while x != 0:','    x -= 1','return x'],/never halts/,'record P:\n    x: int\n    y: int\n\n'],
 ['somehalt','n: int','n == 0',bytes],
 ['somehalt','n: int','n >= 0',bytes,/promise is false.*depending on what it reads/],
 // A call may leave the inputs that the condition is about. Here every call with b == -1 comes back to one.
 ['somehalt','a: int, b: int','a > 2',['if b == -1:','    return f(f(0, b), f(a - 1, b))','if f(a - 3, b - 1) > 0:','    return 1','return f(f(a + 5, a + 3), b - 1)'],/promise is false/],
 ['somehalt','a: int, b: int','a > 0 and b > 2',['if b <= 2:','    return f(a, b)','if a <= 1:','    return 1','if f(a - 1, b - 1) > 0:','    return 1','return f(a - 1, b)'],/No proof|promise is false/],
 ['splithalt','a: int, b: int','a > 2',['if b == -1:','    return f(f(0, b), f(a - 1, b))','if a > 2:','    return 1','return f(f(a, b), b)'],/NotDependent|exactly|never halts/],
 ['somehalt','n: int','n >= 1 and n <= 9',['if n == 1:','    return 1','if n < 1:','    return f(n)','return f(f(n - 1))']],
 ['somehalt','n: int','n >= 1',['if n == 1:','    return 1','if n < 1:','    return f(n)','return f(f(n - 1) - 1)'],/never halts|No proof|none halts/],
 ['splithalt','n: int','n >= 0',down('x != 0','x -= 1')],
 ['splithalt','n: int','n >= 1',down('x != 0','x -= 1'),/Among the others, it halts/],
 ['splithalt','n: int','n >= -1',down('x != 0','x -= 1'),/that meet it, it never halts when n <= -1/],
 ['splithalt','n: int','n >= 0 and n % 2 == 0',two],
 ['splithalt','n: int','n % 2 == 0 and n > -2',two],
 ['splithalt','n: int','n >= 0',['if n == 0:','    return 0','return f(n - 1) + n']],
 ['splithalt','n: int','n <= 2',collatz,/To promise only those, use somehalt def/],
 ['splithalt','n: int','n <= 1',['var x: int = 1','while x != n:','    x = 3 * x','return x'],/needs an answer for every input.*Not decided/],
 ['splithalt','n: int','n <= 0',down('x != 0','x -= 1'),/exactly the inputs that halt/],
]){
 const s=(head||'')+k+' def f('+params+') -> int when '+when+':\n'+body.map(l=>'    '+l+'\n').join(''),c=R.check(s);
 if(no)ok(!c.ok&&c.code==={somehalt:'UnboundedError',splithalt:'NotDependentError'}[k]&&no.test(c.message),s,c.ok,c.code,c.message);
 else{ok(c.ok&&c.mode===k&&c.claimed===k,s,c.code,c.message);ok(emit(s).ok&&emit(s).service,'steps are counted',s)}
 // The condition refuses no input. It is only what the claim is about.
 if(c.ok&&params==='n: int'&&!/read_byte|g\(/.test(s))for(const n of [-3n,0n,4n]){const a=R.run(s,[n],{fuel:2000}),b=R.run(s.replace(k+' ','mayhalt ').replace(' when '+when,''),[n],{fuel:2000});ok(a.ok===b.ok&&a.value===b.value&&a.code===b.code,'the condition changed a run',s,n,a.code,b.code)}
}
// A condition teaches the checker nothing: this index may still be outside.
ok(R.check('somehalt def f(i: int) -> int when 0 <= i < 3:\n    let a: int[=3] = [1, 2, 3]\n    var x = i\n    while x != 0:\n        x -= 1\n    return a[i]\n').code==='OutOfBoundsError','index');
ok(R.check(g+'somehalt def f(i: int) -> int when 0 <= i < 3:\n    list a = [1, 2, 3]\n    let y: int = g(i)\n    return a[i] + y\n').code==='OutOfBoundsError','list index');
// The machine must say that a program is unsafe, also when nothing after an endless loop is reached for some inputs.
ok(!H.decide('def f(a: int[4], n: int) -> int:\n    while n != 0:\n        pass\n    return a[n]\n').ok,'unsafe');
ok(R.check('somehalt def f(xs: int[8], d: int) -> int when len(xs) >= 1:\n    while d != 0:\n        pass\n    return xs[0]\n').code==='OutOfBoundsError','length');
ok(R.check('somehalt def f(n: int, d: int) -> int when d != 0:\n    return n / d\n').code==='DivideByZeroError','divisor');
// Neither claim lets a halt function call it, even with an argument that is known to halt.
for(const k of ['somehalt def f(n: int) -> int when n >= 0','splithalt def f(n: int) -> int'])for(const to of ['halt ','','mayhalt ']){
 const c=R.check(k+':\n    var x = n\n    while x != 0:\n        x -= 1\n    return x\n\n'+to+'def h() -> int:\n    return f(5)\n');
 ok(to!=='mayhalt '?!c.ok&&c.code==='UnboundedError'&&/f does not promise to halt for every input/.test(c.message):c.ok&&c.mode==='mayhalt',k,to,c.mode,c.message);
}
for(const [s,re] of [['somehalt def f(n: int) -> int:',/when n >= 0:.*splithalt def/],['halt def f(n: int) -> int when n > 0:',/Only somehalt def and splithalt def/],['def f(n: int) -> int when n > 0:',/Only somehalt/],['nohalt def f(n: int) when n > 0:',/Only somehalt/]])
 {const c=R.check(s+'\n    return n\n');ok(c.code==='SyntaxError'&&re.test(c.message),s,c.code,c.message)}
for(const w of ['m > 0','n > 0.5','n','n / 2 == 1','n % 0 == 1','n % n == 0','g(n) > 0'])ok(!R.check(def('somehalt ','n: int','return n').replace('int:','int when '+w+':')).ok,'condition',w);
ok(R.check('def when(when: int) -> int:\n    let x = when\n    return x\n').ok,'when is an ordinary name elsewhere');
// What the machine offers for a program that it cannot decide is accepted as it is.
{const s=def('','n: int',...collatz),d=H.decide(s);ok(d.keyword==='somehalt'&&d.promise==='somehalt def f(n: int) -> int when '+d.halts[0].when+':'&&R.check(s.replace('def f(n: int) -> int:',d.promise)).ok,'offer',d.promise)}
// The message says what was found.
const says=(s,re)=>{const c=R.check(s);ok(!c.ok&&re.test(c.message),s,c.message)};
says(def('halt ','n: int',...down('x != 0','x = x - 1')),/halts when n >= 0.*never halts when n <= -1/);
says(def('nohalt ','n: int',...down('x != 0','x = x - 1')),/can halt.*n >= 0/);
says(def('splithalt ','n: int',...down('x > 0','x = x - 1')),/always halts. Use halt def/);
says(def('splithalt ','n: int',...down('x * x >= 0','x = x + 1')),/never halts. Use nohalt def/);
says(g+def('halt ','n: int','return g(n)'),/g has no halting proof/);
// So does the machine. No run of wild has ever been seen to end, or to repeat.
const wild=require(src+'/halt.js').decide('mayhalt def wild() -> int:\n    var x = 7\n    while x != 1:\n        if x % 2 == 0:\n            x = x / 2\n        else:\n            x = 5 * x + 1\n    return x\ndef f(n: int) -> int:\n    return wild() + n\n');
ok(wild.verdict==='unknown'&&String(wild.unknown)==='anything, because wild has no halting proof','blame',wild.unknown);
says(serve+def('halt ','n: int','if n == 0:','    return 0','return serve(n)'),/serve never halts/);
// Any function can carry a claim, and a false one is found wherever it stands.
for(const [k,good] of [['halt ',near],['splithalt ',raw],['mayhalt ',raw]]){
 ok(R.check(k+good+def('mayhalt ','n: int','return g(n)')).ok,k,'helper');
 if(k==='halt ')ok(R.check(k+raw+def('mayhalt ','n: int','return g(n)')).code==='UnboundedError','false helper claim');
 if(k==='splithalt ')ok(R.check(k+near+def('mayhalt ','n: int','return g(n)')).code==='NotDependentError','false helper claim');
}
ok(R.check('nohalt '+raw+def('mayhalt ','n: int','return g(n)')).code==='NotForeverError','false helper claim');
// Halting reaches every callee: one function without a proof, at any depth, refuses the claim. Even where that call would return.
for(let depth=1;depth<=6;depth++)for(const at of ['n','5'])for(const [leaf,sound] of [[near,true],[g,false],[serve,false]]){
 const base=/def (\w+)/.exec(leaf)[1],name=i=>i?'h'+i:base;let s=leaf;
 for(let i=1;i<depth;i++)s+=def('mayhalt ','n: int','return '+name(i-1)+'(n) + 1').replace('def f','def '+name(i));
 const last='return '+name(depth-1)+'('+at+')',c=R.check(s+def('halt ','n: int',last));
 ok(sound?c.mode==='halt':c.code==='UnboundedError','callees',depth,at,c.code);
 // A claim on a function in the middle is held to the same rule.
 if(depth>1)ok(R.check((s+def('mayhalt ','n: int',last)).replace('mayhalt def '+name(depth-1),'halt def '+name(depth-1))).ok===sound,'claim in the middle',depth,at);
}
// Only calls count, on every branch.
ok(R.check(g+def('halt ','n: int','return n')).mode==='halt'&&R.check(g+def('halt ','n: int','if n == 7:','    return g(n)','return n')).code==='UnboundedError','calls on one branch');
// A nohalt function needs no result type, even when only the halting machine can prove the claim.
{const s=t=>'nohalt def g(n: int):\n    var x: int = n\n    while '+t+':\n        x += 1\n\n';
 ok(R.check(s('x * x >= 0')).mode==='nohalt'&&R.check(s('x * x >= 0')+def('splithalt ','n: int','if n == 0:','    return 5','return g(n)')).mode==='splithalt'&&R.check(s('x != 0')).code==='NotForeverError','nohalt without a result type')}
ok(R.check(def('','n: int','return n').replace(' -> int','').replace('return n','print(n)')+'\n'+def('','n: int','return n').replace('def f','def h')).ok&&R.check('def h(n: int):\n    print(n)\n\n'+def('','n: int','return h(n)')).code==='TypeMismatchError','result type of a helper');
ok(!('final' in R.check(def('halt ','n: int',...collatz))),'result shape');
// Safety is required under every keyword.
for(const k of ['','mayhalt ','halt ','nohalt ','splithalt '])for(const [body,code] of [[['return 10 / n'],'DivideByZeroError'],[['var a: int[=3] = 0','return a[n]'],'OutOfBoundsError'],
 [['while n != 3:','    if 1 / n == 0:','        return 1','return 0'],'DivideByZeroError'],[['return missing'],'NameError'],[['var x: int[0..9] = n','return x'],'RangeError']])
 {const c=R.check(def(k,'n: int',...body));ok(c.code===code||(!k||k==='halt ')&&c.code==='UnboundedError',k,body,c.code)}   // of two errors, a halt def shows the missing proof
// A function may use what it promises about its own result, but the promise still has to be proved.
const promise=(p,...b)=>R.check(def('','n: int','ensure '+p,...b));
ok(promise('result > n','if n > 100:','    return n + 1','return f(f(n + 11))').ok,'promise');
ok(promise('result > n','if n > 100:','    return n - 10','return f(f(n + 11))').code==='CounterexampleError'||!promise('result > n','if n > 100:','    return n - 10','return f(f(n + 11))').ok,'false promise');
ok(!promise('result >= 0','if n > 100:','    return n - 200','return f(n + 1) * f(n + 2)').ok,'false promise');
ok(R.check('mayhalt def f(n: int) -> int[0..9]:\n    if n == 0:\n        return 9\n    return f(n - 1) % 5 + 5\n').ok&&!R.check('mayhalt def f(n: int) -> int[0..9]:\n    if n == 0:\n        return 9\n    return f(n - 1) + 1\n').ok,'range of its own result');
// Errors from its own calls must be handled too.
{const s=h=>'mayhalt def f(n: int) -> Result[int]:\n    if n == 0:\n        return error(EmptyError)\n    match f(n - 1):\n        ok(v):\n            return v\n        err(EmptyError):\n            return '+h+'\n';
 const r=R.run(s('n'),[3n]);ok(r.ok&&r.value===1n,'own errors',r.code);
 ok(!R.check(s('n').replace(/        err[^]*/,'')).ok,'own error not handled');
 ok(R.check(s('10 / (n - 1)')).code==='UnhandledError','a new failure comes back through its own calls')}
// The words can still be names.
ok(R.run('def f(halt: int, nohalt: int) -> int:\n    let mayhalt: int = halt + nohalt\n    let splithalt: int = mayhalt * 2\n    return splithalt\n',[1n,2n]).value===6n,'names');
ok(R.check('service loop\nhalt def f(n: int) -> int:\n    return n\n').code==='PolicyError','directive and keyword');

// The interpreter and the native program: helpers, recursion, limits and the end of the stack.
const programs={
 ack:[def('mayhalt ','m: int, n: int',...ack.filter(s=>!/^(require|ensure)/.test(s))),[[[2,3],null],[[2,3],43],[[2,3],42],[[2,3],0]]],   // halts for some inputs only
 deep:[def('mayhalt ','n: int','if n == 0:','    return 0','return max(f(n - 1), n)'),[[[500],null],[[500],500],[[500],499],[[-1],20]]],
 helper:[g+def('mayhalt ','n: int, k: int','var s: int = 0','for i in range(3):','    s += g(n - i) + i','if k > 0:','    return f(n, k - 1)','return s'),[[[9,2],null],[[9,2],74],[[9,2],73],[[1,0],40]]],
 huge:[g+def('mayhalt ','n: int, k: int','if g(k) > 0:','    return 0','return n * n * n'),[[['99999999999999999999',3],null],[['4000000000',3],3],[['4000000000',3],2]]],
 again:[def('mayhalt ','n: int, k: int','if k == 0:','    return n * n','return max(f(n, k - 1), k)'),[[['4000000000',5],5],[['4000000000',5],4],[['4000000000',5],null]]],   // too big for a machine word after five steps
 result:['mayhalt def h(n: int) -> Result[int]:\n    if n == 7:\n        return error(EmptyError)\n    if n == 0:\n        return 5\n    return h(n - 1)\n\n'+def('mayhalt ','n: int','match h(n):','    ok(v):','        return v','    err(EmptyError):','        return -1'),[[[3],null],[[9],null],[[9],2],[[9],1],[[-1],30]]],
 pair:['record P:\n    x: int\n    y: int\n\nmayhalt def walk(n: int, a: int) -> P:\n    var x: int = n\n    var y: int = a\n    while x != 0:\n        x -= 1\n        y += x\n    return P(y, a)\n\n'+def('mayhalt ','n: int','let p: P = walk(n, 2)','return p.x * p.y'),[[[5],null],[[5],5],[[5],4],[[-5],33]]],
 list:['mayhalt def f(xs: int[4], i: int) -> int:\n    if i == len(xs):\n        return 0\n    if i >= 0 and i < len(xs):\n        return xs[i] + f(xs, i + 1)\n    return f(xs, i + 1)\n',[[[[4,5,6],0],null],[[[4,5,6],-2],5],[[[4,5,6],-2],4],[[[4,5,6],4],25]]],
 print:['mayhalt def h(n: int, a: int, b: int) -> int:\n    if n == 0:\n        return 0\n    let left: int = h(n - 1, a, 6 - a - b)\n    print(a * 10 + b)\n    return left + 1 + h(n - 1, 6 - a - b, b)\n\n'+def('mayhalt ','n: int','return h(n, 1, 3)'),[[[3],null],[[3],14],[[3],13]]],
 serve:[serve+def('splithalt ','n: int','if n < 0:','    return 0','return serve(n)'),[[[-1],null],[[-1],0],[[4],3]]],
 proved:[def('halt ','n: int','if n % 2 == 0:','    return n','if n % 3 == 1:','    return f(n + 1)','return f(n / 2)'),[[[81],null],[['-99999999999999999999'],null]]]};
const d=fs.mkdtempSync(path.join(os.tmpdir(),'keywords-')),text=a=>Array.isArray(a)?'['+a+']':String(a),big=a=>Array.isArray(a)?a.map(BigInt):BigInt(a);
const build=name=>new Promise((yes,no)=>{const e=emit(programs[name][0]);ok(e.ok,name,e.message);const f=path.join(d,name);fs.writeFileSync(f+'.cpp',e.code);
 cp.execFile('g++',['-std=c++17','-O1','-Wall','-Wextra','-Werror','-Wno-unused-but-set-variable','-Wno-unused-parameter','-fsanitize=address,undefined','-fno-sanitize-recover=all',f+'.cpp','-lgmpxx','-lgmp','-o',f],(e,_,err)=>e?no(Error(name+'\n'+err.slice(0,900))):yes())});
(async()=>{try{
 const names=Object.keys(programs);for(let i=0;i<names.length;i+=4)await Promise.all(names.slice(i,i+4).map(build));
 const env={...process.env,ASAN_OPTIONS:'detect_leaks=0'},native=(n,args)=>{const r=cp.spawnSync(path.join(d,n),args,{env,timeout:240000});return {code:r.status,out:String(r.stdout),err:String(r.stderr).trim()}};
 for(const [name,[s,cases]] of Object.entries(programs))for(const [args,limit] of cases){
  let out='';const r=R.run(s,args.map(big),{...limit===null?{}:{fuel:limit},writeLine:x=>{out+=x+'\n';return true}}),n=native(name,[...args.map(text),...limit===null?[]:[String(limit)]]);
  ok(limit===null||['FuelExhaustedError',undefined].includes(r.code),name,r.code);
  ok(n.out===out+(r.ok?r.value+'\n':'')&&n.err===(r.ok?'':r.code),name,JSON.stringify(args),limit,JSON.stringify(n),r.code,r.value,out);
 }
 // The exact last step: one less is not enough.
 const full=(n,...a)=>{const [s]=programs[n];let k=0;while(R.run(s,a.map(big),{fuel:k}).code==='FuelExhaustedError')k++;return k};
 ok(full('ack',2,3)===43&&full('deep',500)===500&&full('helper',9,2)===74,'step counts',full('ack',2,3),full('helper',9,2));
 // Exercise stack exhaustion in both engines without allocating a million VM frames.
 for(const n of ['deep']){const v=R.run(programs[n][0],[-1n],{depth:4096}),x=native(n,['-1']);ok(v.code==='HostLimitError'&&x.err.endsWith('HostLimitError')&&x.code===1,'stack',v.code,JSON.stringify(x))}
 // A program that is proved to halt takes no step limit.
 ok(native('proved',['81','5']).err==='ArityError','limit on a proved program');
 console.log('PASS '+checks+' checks of halt, nohalt, mayhalt and splithalt.');
}finally{fs.rmSync(d,{recursive:true,force:true})}})().catch(e=>{console.error(e.message);process.exitCode=1});
