'use strict';
// node safety.js [--src DIR]. Division by zero and indexes outside an array: what is refused, the three answers, the repair and the command.
const fs=require('node:fs'),path=require('node:path'),{spawnSync}=require('node:child_process'),at=process.argv.indexOf('--src');
const S=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),from=n=>require(path.join(S,n));
const R=from('engine.js'),D=from('safety.js'),H=from('halt.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.map(w=>typeof w==='string'?w:JSON.stringify(w,(k,v)=>typeof v==='bigint'?String(v):v)).join(' '))};
const when=xs=>D.merge(xs).map(x=>x.when).join(' | ');
const accept=(name,src)=>{const r=R.check(src);ok(r.ok,name,r.message);return r};
const refuse=(name,src,part,code)=>{const r=R.check(src);ok(!r.ok&&(!code||r.code===code)&&r.message.includes(part),name,r)};
const run=(src,...args)=>{const r=R.run(src,args);return r.ok?r.value:r.code};
const bad=['DivideByZero','OutOfBounds'];

// ---- One operation, three answers: [body, verdict of the function, unsafe inputs, [answer per site]]
const one=(body,sign='n: int',more='')=>'def f('+sign+') -> int:\n'+more+body.split('\n').map(l=>'    '+l+'\n').join('');
const table=[
 ['return 10 / n','depends','n == 0',['depends']],
 ['return 10 % n','depends','n == 0',['depends']],
 ['return 10 / (2 * n + 1)','safe','',['safe']],
 ['return 10 / (n - n)','unsafe','always',['unsafe']],
 ['return 10 / (n * n + 1)','safe','',['safe']],
 ['return 10 / (n - 3) / (n + 2)','depends','n == -2 | n == 3',['depends','depends']],
 ['if n == 0:\n    return 0\nreturn 10 / n','safe','',['safe']],
 ['if n != 0:\n    return 0\nreturn 10 / n','depends','n == 0',['unsafe']],
 ['if n > 5 and 10 / (n - 5) > 1:\n    return 1\nreturn 0','safe','',['safe']],
 ['if n > 4 and 10 / (n - 5) > 1:\n    return 1\nreturn 0','depends','n == 5',['depends']],
 ['if n > 4 or 10 / (n - 5) > 1:\n    return 1\nreturn 0','safe','',['safe']],
 ['if n > 4 or 10 / (n - 3) > 1:\n    return 1\nreturn 0','depends','n == 3',['depends']],
 ['var x = n\nwhile x > 0:\n    x = x - 1\nreturn 7 / x','depends','n >= 0',['depends']],
 ['var x = 2 * n + 1\nvar i = 0\nwhile i < 9:\n    x = x + 2\n    i = i + 1\nreturn 7 / x','safe','',['safe']],
 ['let t = [3, 1, 4]\nreturn t[n]','depends','n <= -1 | n >= 3',['depends']],
 ['let t = [3, 1, 4]\nreturn t[n % 3]','depends',null,['depends']],
 ['let t = [3, 1, 4]\nreturn t[((n % 3) + 3) % 3]','safe','',['safe']],
 ['let t = [3, 1, 4]\nreturn t[n * n + 3]','unsafe','always',['unsafe']],
 ['var a: int[=4] = 0\na[n] = 5\nreturn a[0]','depends','n <= -1 | n >= 4',['depends','safe']],
 ['var a: int[=4] = 0\nvar i = 0\nwhile i < n:\n    a[i] = i\n    i = i + 1\nreturn a[0]','depends','n >= 5',['depends','safe']],
 ['var g: int[=2][=3] = 0\ng[n][1] = 5\nreturn g[1][n]','depends','n <= -1 | n >= 2',['depends','safe']],
 ['if n <= 0:\n    return 1\nreturn f(n - 1) + 10 / (n - 4)','depends','n >= 4',['depends']],
 ['var x = n\nwhile 10 / x < 99:\n    x = x - 1\nreturn x','depends','n >= 0',['depends'],'mayhalt '],
];
for(const [body,verdict,unsafe,sites,modifier=''] of table){
 const src=modifier+one(body),r=D.decide(src),c=R.check(src);
 ok(r.ok&&r.verdict===verdict&&(r.exact||unsafe===null),src,r.verdict,r.message);
 if(unsafe!==null)ok(when(r.unsafe)===unsafe,src,when(r.unsafe));
 const got=r.sites.map(s=>s.verdict);ok(sites.length===got.length&&sites.every((s,i)=>s===got[i]),src,got);
 // Only a safe program is accepted. A refusal names an input that shows why.
 ok(c.ok===(verdict==='safe'),src,c.message);
 if(!c.ok)ok(bad.includes(c.code)&&(c.message.includes('This happens')||/always zero|outside every/.test(c.message)),src,c);
 const text=D.report(D.program(src));for(const s of r.sites)ok(text.includes(D.words[s.kind][s.verdict]+' · line '+s.line),text);
 ok(text.includes('Refused.')===!c.ok,text);
 // Examples are real runs.
 for(const x of r.unsafe)if(x.args)ok(r.side(x.args).verdict==='unsafe',src,x.example);
 for(const x of r.safe)if(x.args&&x.value!==undefined){ok(r.side(x.args).verdict==='safe',src,x.example);if(c.ok)ok(typeof run(src,...x.args)==='bigint',src)}
 // With the suggested requirement it is accepted, and it takes exactly the inputs of that part.
 if(verdict==='depends'&&unsafe!==null)ok(r.repair,src,'no repair');
 if(r.repair){
  accept('repaired',r.repair.source);
  for(let n=-9;n<10;n++){const side=r.side([BigInt(n)]).verdict;if(side==='unknown')continue;const v=run(r.repair.source,BigInt(n));ok(!bad.includes(v)&&(v==='Invalid'||side!=='unsafe')&&!(r.repair.all&&v==='Invalid'&&side==='safe'),src,r.repair.lines,n,v,side)}
 }
}
const said=D.report(D.program(one('return 10 / n')));
ok(said.includes('MAY BE ZERO · line 2 · 10 / n')&&said.includes('Unsafe when n == 0')&&said.includes('Safe when n != 0')&&said.includes('  n: nonzero int   Every caller')&&said.includes('  require n != 0   Every caller')&&said.includes('  -> Result[int]   The caller'),said);
ok(D.report(D.decide(one('return 10 / (n - n)'))).includes('IS ZERO · line 2'));
ok(D.report(D.decide(one('return 10 / (2 * n + 1)'))).includes('IS NOT ZERO · line 2'));

// ---- Ranges and requirements count
ok(D.decide(one('return 10 / n','n: int[1..9]')).verdict==='safe');
ok(D.decide(one('return 10 / n','n: int[0..9]')).verdict==='depends');
ok(D.decide(one('return xs[i]','xs: int[8], i: int','    require i >= 0 and i < len(xs)\n')).verdict==='safe');
{const r=D.decide(one('return xs[i]','xs: int[8], i: int'));ok(when(r.unsafe)==='i <= -1 | len(xs) <= i');
 ok(r.repair.all&&run(r.repair.source,[6n,8n],1n)===8n&&run(r.repair.source,[6n,8n],2n)==='Invalid',r.repair)}
ok(when(D.decide(one('return a / (a - b)','a: int, b: int')).unsafe)==='a == b');
// The repair rules out each unsafe region, and nothing else.
{const lines=(...x)=>D.decide(one(...x)).repair;
 let r=lines('return 60 / a / b','a: int, b: int');ok(r.all&&r.lines.slice().sort().join()==='require a != 0,require b != 0',r);
 r=lines('return 10 / (n - 3) / (n + 2)');ok(r.all&&r.lines.join()==='require n != -2,require n != 3',r);
 r=lines('var a: int[=4] = 0\na[n] = 5\nreturn a[0]');ok(r.all&&r.lines.join()==='require n >= 0,require n <= 3',r)}
// A requirement may leave out one number.
const share='def share(total: int, people: int) -> int:\n    require people != 3\n    return total / (people - 3)\n\n';
accept('all but one number',share);ok(run(share,8n,5n)===4n&&run(share,8n,3n)==='Invalid');
accept('the caller proves it',share+'def f(n: int) -> int:\n    if n == 3:\n        return 0\n    return share(9, n)\n');
refuse('the caller does not',share+'def f(n: int) -> int:\n    if n == 4:\n        return 0\n    return share(9, n)\n','requirements of share','Range');

// ---- No function may fail, and no word allows it
const avg=head=>head+'\n    return total / count\n',sig='def avg(total: int, count: int) -> int';
refuse('plain def',avg(sig+':'),'for example in avg(0, 0)','DivideByZero');
for(const w of ['nofail','fail','splitfail','mayfail']){refuse(w,avg(w+' '+sig+':'),'','Syntax');refuse('halt '+w,avg('halt '+w+' '+sig+':'),'','Syntax');refuse(w+' when',avg(w+' '+sig+' when count == 0:'),'','Syntax')}
for(const w of ['halt','nohalt','mayhalt','splithalt','somehalt'])refuse(w,avg(w+' '+sig+(w==='somehalt'?' when total > 0:':':')),'',w==='nohalt'?undefined:'DivideByZero');
refuse('a condition about halting excuses nothing',avg('somehalt '+sig+' when count != 0:'),'','DivideByZero');
accept('they are ordinary names','def fail(mayfail: int) -> int:\n    return mayfail + 1\n');
accept('handled with if',sig+':\n    if count == 0:\n        return 0\n    return total / count\n');
accept('handled with match',sig+':\n    match total / count:\n        ok(v):\n            return v\n        err(DivideByZeroError):\n            return -1\n');
{const r=D.decide('def f(a: int, b: int) -> int:\n    match 7 / (b / (a - 5)):\n        ok(v):\n            return v\n        err(DivideByZeroError):\n            return 0\n');
 ok(r.exact&&when(r.unsafe)==='a == 5'&&r.sites.length===1&&r.side([5n,1n]).verdict==='unsafe'&&r.side([4n,0n]).value==='0','a match handles its own operation, not one inside it',when(r.unsafe),r.sites)}
accept('required',avg(sig+':\n    require count != 0'));

// ---- An error that a helper returns is the caller's to handle
const result='def share(total: int, people: int) -> Result[int]:\n    return total / (people - 3)\n\n';
accept('a Result',result);
for(const [n,body] of [['returned','return share(t, p)'],['kept','let x = share(t, p)\n    return x + 1'],['in a sum','return share(t, p) + 1'],['as an argument','return max(share(t, p), 0)'],['in a test','if share(t, p) > 0:\n        return 1\n    return 0'],['as a divisor','return 10 / share(t, p)'],['as an index','let a = [1, 2, 3]\n    return a[share(t, p)]'],['twice removed','return again(t, p)']])
 refuse('unhandled, '+n,result+(n==='twice removed'?'def again(t: int, p: int) -> Result[int]:\n    return share(t, p)?\n\n':'')+'def f(t: int, p: int) -> int:\n    '+body+'\n','may return an error. Handle it with match','DivideByZero');
{const src=result+'def f(t: int, p: int) -> int:\n    match share(t, p):\n        ok(v):\n            return v\n        err(DivideByZeroError):\n            return -1\n';
 accept('handled',src);ok(run(src,8n,3n)===-1n&&run(src,8n,5n)===4n)}
{const src=result+'def f(t: int, p: int) -> Result[int]:\n    let x = share(t, p)?\n    return x + 1\n';accept('passed on',src);ok(run(src,8n,3n)==='DivideByZeroError'||run(src,8n,3n)==='DivideByZero',run(src,8n,3n));ok(run(src,8n,5n)===5n)}
refuse('a Result covers only what is returned or marked with ?','def f(t: int, p: int) -> Result[int]:\n    let x = t / p\n    return x + 1\n','','DivideByZero');

refuse('nothing to pass on','mayhalt def down(n: int) -> Result[int]:\n    if n <= 0:\n        return 1\n    return down(n - 1)? + 1\n','No error to propagate');
{const src='def ladder(n: int) -> Result[int]:\n    if n <= 0:\n        return 1\n    return ladder(n - 1)? + (10 / (n - 4))?\n';
 accept('a Result from a function that calls itself',src);ok(run(src,3n)===-17n&&/^DivideByZero/.test(run(src,9n)));
 refuse('its caller has to handle it',src+'\ndef f(n: int) -> int:\n    return ladder(n)\n','ladder may return an error','DivideByZero')}
// What is handled is reported too, with the inputs that need it.
{const r=D.decide('def f(i: int, n: int) -> Result[int]:\n    let t = [3, 1, 4]\n    let a = t[i]?\n    let b = 9 / 3\n    match a / n:\n        ok(v):\n            return v / (2 * n + 1)\n        err(DivideByZeroError):\n            return b\n'),h=r.handled;
 ok(r.verdict==='safe'&&h.length===3&&h.map(x=>x.how).join()==='caller,here,caller',h);
 ok(when(h[0].unsafe)==='i <= -1 | i >= 3'&&h[0].error==='OutOfBoundsError',when(h[0].unsafe));
 ok(when(h[1].unsafe).includes('n == 0')&&h[1].error==='DivideByZeroError',when(h[1].unsafe));ok(h[2].verdict==='safe'&&h[2].exact,h[2]);
 const t=D.report(r);ok(t.includes('HANDLED · line 3 · t[i]')&&t.includes('The caller gets OutOfBoundsError as a Result when i <= -1')&&t.includes('The program handles DivideByZeroError itself')&&t.includes('It is never needed.'),t)}

// ---- The other repairs: a type, and a Result
const back='def f(n: int) -> int:\n    if n <= 0:\n        return 1\n    return f(n - 1) + 10 / (n - 4)\n';
const knot='mayhalt def g(n: int) -> int:\n    require n > 1\n    var x: int = n\n    var c: int = 0\n    while x > 1:\n        if x % 2 == 0:\n            x = x / 2\n        else:\n            x = 3 * x + 1\n        c = c + 1\n    return 10 / (c - 1111)\n';
{const fix=src=>D.program(src).repairs.map(x=>{accept('repair '+x.how,x.source);return x.how+' '+x.lines.join(' ')+(x.all?'':' part')}).join(' | ');
 ok(fix(avg(sig+':'))==='type count: nonzero int | require require count != 0 | result -> Result[int]',fix(avg(sig+':')));
 ok(fix(one('var a: int[=4] = 0\na[n] = 5\nreturn a[0]')).startsWith('type n: int[0..3] | require'),fix(one('var a: int[=4] = 0\na[n] = 5\nreturn a[0]')));
 ok(!fix(share.replace('    require people != 3\n','')).includes('type'));
 const loose=D.program('def f(t: int, p: int) -> Result[int]:\n    let x = t / p\n    return x + 1\n').repairs.at(-1);ok(loose.how==='result'&&loose.source.includes('let x = (t / p)?')&&loose.lines[0]==='? after the operation',loose);
 const deep=D.program(back).repairs.at(-1);ok(deep.how==='result'&&deep.source.includes('return f(n - 1)? + (10 / (n - 4))?'),deep);
 const lost=D.program(knot).repairs;ok(lost.length===1&&lost[0].how==='result',lost)}
ok(D.report(D.program(one('var a: int[=4] = 0\na[n] = 5\nreturn a[0]'))).includes('  if in the function'));ok(D.report(D.program(avg(sig+':'))).includes('  if or match in the function'));
accept('nonzero int','def f(t: int, p: nonzero int) -> int:\n    return t / p\n\ndef g(t: int, p: int) -> int:\n    if p == 0:\n        return 0\n    return f(t, p)\n');
refuse('nonzero int without a proof','def f(t: int, p: nonzero int) -> int:\n    return t / p\n\ndef g(t: int, p: int) -> int:\n    return f(t, p)\n','must be nonzero','Nonzero');

// ---- That covers every callee, at any depth
const mean='def mean(t: int, n: int) -> int:\n    return t / n\n\n';
refuse('an unsafe helper',mean+'def f(t: int) -> int:\n    return mean(t, 2)\n','mean(0, 0)','DivideByZero');
{const r=D.program(mean+'def f(t: int) -> int:\n    return mean(t, 2)\n');
 ok(r.name==='mean'&&r.accepted===false&&r.repair.lines.join()==='require n != 0',r.name,r.repair);accept('the whole program, repaired',r.repair.source)}
const need='def mean(t: int, n: int) -> int:\n    require n != 0\n    return t / n\n\ndef g(t: int, n: int) -> int:\n    require n > 0\n    return mean(t, n) + 1\n\n';
accept('at depth two',need+'def f(n: int) -> int:\n    if n < 1:\n        return 0\n    return g(4, n)\n');
refuse('at depth two, one short',need+'def f(n: int) -> int:\n    if n < 0:\n        return 0\n    return g(4, n)\n','','Range');
{const r=D.program(need+'def f(xs: int[3], i: int) -> int:\n    return g(xs[i], 5)\n');ok(!r.accepted&&r.name==='f'&&when(r.unsafe)==='i <= -1 | len(xs) <= i',r.name,when(r.unsafe))}
{const r=D.program(need+'def f(n: int[1..9]) -> int:\n    return g(5, n)\n');ok(r.accepted&&r.helpers.length===1&&r.helpers[0].name==='mean'&&r.helpers[0].verdict==='safe')}

// ---- Functions that call themselves
{const r=D.decide(back);ok(when(r.unsafe)==='n >= 4'&&when(r.safe)==='n <= 3'&&r.exact,'by induction over the calls',when(r.unsafe),when(r.safe));
 ok(r.side([9n]).verdict==='unsafe'&&r.side([3n]).verdict==='safe'&&r.side([9n]).at.line===4);refuse('unsafe recursion',back,'This happens when n >= 4','DivideByZero')}
// Each larger input is bad at 1 / n already, so the other division never gets its turn.
{const r=D.decide('def f(n: int) -> int:\n    if n <= 0:\n        return 1 / n\n    return f(n - 1) + 5 / (n - 4)\n');
 ok(when(r.unsafe)==='n >= 0'&&r.sites.length===2&&r.sites[1].verdict!=='unsafe'&&!r.sites[1].unsafe.length,'an earlier one hides this one',when(r.unsafe),r.sites)}
{const r=D.decide('def f(n: int[1..9]) -> int:\n    if n <= 1:\n        return 1\n    return 10 / f(n - 1)\n');ok(!(r.verdict==='unsafe'&&r.exact),'its own result is any number',r.verdict)}
refuse('its own result may be the bad one','def f(n: int) -> int:\n    if n <= 0:\n        return 5\n    return 10 / (f(n - 1) - 5)\n','f(1)','DivideByZero');
{const r=D.decide('def f(n: int) -> int:\n    if n == 0:\n        return 10 / n\n    return f(n + 1) + 1\n');ok(!(r.verdict==='unsafe'&&r.exact),'no induction without an end',r.verdict)}

// ---- An operation that no run reaches is fine, and what is not known is refused
accept('no run gets there','def f(n: int) -> int:\n    require n != 0\n    if n != 0:\n        return 0\n    return 10 / n\n');
refuse('no proof, no program',knot,'','DivideByZero');
{const r=D.program(knot),t=D.report(r);ok(r.verdict==='unknown'&&!r.exact&&t.startsWith('UNKNOWN · g')&&t.includes('Refused.'),t)}

// ---- One input
{const src=avg(sig+':'),a=D.decide(src,{args:[8n,0n]}),b=D.decide(src,{args:[8n,2n]});
 ok(a.verdict==='unsafe'&&a.error==='DivideByZeroError'&&a.at.line===2);ok(b.verdict==='safe'&&b.value==='4');
 ok(!D.decide(src,{args:[8n]}).ok);
 const spin=D.decide('def f(n: int) -> int:\n    var x = n\n    while x != 0:\n        x = x - 2\n    return 5 / x\n',{args:[7n]});ok(spin.verdict==='safe',spin)}

// ---- Overflow, underflow, requirements and lists: [name, source, verdict, unsafe inputs, answer for each site that no simple rule proves]
const fold=body=>body.split(';').map(l=>l+'\n').join('');
const later=[
 ['two inputs','def f(a: u8, b: u8) -> u8:;    return a + b','depends','a + b >= 256',['over depends']],
 ['a difference','def f(a: u8, b: u8) -> u8:;    return a - b','depends','b > a',['under depends']],
 ['both ends','def f(n: int) -> int:;    let x: i8 = n * 2;    return x','depends','n <= -65 | n >= 64',['over depends','under depends']],
 ['the middle never overflows','def f(a: i32, b: i32) -> i32:;    return (a + b) / 2','safe','',[]],
 ['i64','def f(a: i64) -> i64:;    return a + 1','depends','a >= 9223372036854775807',['over depends']],
 ['always too large','def f(n: u8) -> u8:;    return n + 256','unsafe','always',['over unsafe']],
 ['an assignment','def f(n: int) -> int:;    var x: int[0..9] = 0;    x = n;    return x','depends','n <= -1 | n >= 10',['over depends','under depends']],
 ['an argument','def g(p: int[0..100]) -> int:;    return p;;def f(n: u8) -> int:;    return g(n)','depends','n >= 101',['over depends']],
 ['nonzero','def g(p: nonzero int) -> int:;    return 9 / p;;def f(n: int) -> int:;    return g(n - 4)','depends','n == 4',['zero depends']],
 ['a requirement','def g(a: int, b: int) -> int:;    require a != b;    return 9 / (a - b);;def f(n: int) -> int:;    return g(n, 7)','depends','n == 7',['need depends']],
 ['only the machine','def f(n: int) -> int[1..4]:;    require n >= 1;    var s = 0;    for i in range(4):;        if n > i:;            s = s + 1;    return s','safe','',null],
 ['a list','def f(n: int) -> int:;    list xs = [4, 5, 6];    return xs[n]','depends','n <= -1 | n >= 3',['index depends']],
 ['replace','def f(n: int) -> int:;    list xs = [4, 5, 6];    replace(xs, n, 1);    return xs[0]','depends','n <= -1 | n >= 3',['index depends','index safe']],
 ['pop','def f(n: int) -> int:;    list xs = [];    for i in range(3):;        if n > i:;            append(xs, i);    let v = pop(xs);    return v','depends','n <= 0',['empty depends']],
 ['append','def f(n: int) -> int:;    list xs: int[3] = [];    for i in range(5):;        if i < n:;            append(xs, i);    return len(xs)','depends','n >= 4',['full depends']],
 ['a border that no number names','def f(n: int) -> int:;    list xs: int[1024] = [1, 2, 3];    var i = 0;    while i < n:;        append(xs, i);        i = i + 1;    return len(xs)','depends','n >= 1022',['full depends']],
 ['a while loop with a list','def f(n: int) -> int:;    list xs = [];    var i = 0;    while i < n and len(xs) < 100:;        append(xs, i);        i = i + 1;    var t = 0;    while len(xs) > 0:;        let v = pop(xs);        t = t + v;    return t','safe','',null],
 ['a loop over a list','def f(n: int) -> int:;    list xs: int[9] = [n, 0];    var t = 0;    for x in xs:;        t = t + x;    return t','safe','',null],
 ['a copy of a list','def f(n: int) -> int:;    list xs: int[9] = [n, 8];    snapshot s = xs;    clear(xs);    return s[1] + len(xs)','safe','',null],
 ['a type and a requirement','def g(a: int[-2..5]) -> int:;    require a >= 1;    return 10 / a;;def f(n: int[-2..5]) -> int:;    return g(n)','depends','n <= 0',null],
 ['a type and two requirements','def g(a: u8) -> int:;    require a >= 9 and a <= 20;    return a;;def f(n: int) -> int:;    return g(n)','depends','n <= 8 | n >= 21',null],
];
for(const [name,body,verdict,unsafe,sites] of later){
 const src=fold(body),r=D.decide(src),c=R.check(src);
 ok(r.ok&&r.verdict===verdict&&r.exact,name,r.verdict,r.message,when(r.unsafe||[]));ok(when(r.unsafe)===unsafe,name,when(r.unsafe));
 if(sites){const got=r.sites.map(s=>s.kind+' '+s.verdict);ok(got.join()===sites.join(),name,got)}
 ok(c.ok===(verdict==='safe'),name,c.message);
 if(verdict==='depends'){
  ok(r.repairs.length,name,'has no repair');
  for(const x of r.repairs)accept(name+' repaired by '+x.how,x.source);
  ok(!c.ok&&['Range','Nonzero','OutOfBounds','Empty','Capacity'].includes(c.code)&&c.message.includes('This happens when '),name,c);
 }
 ok(!/undefined|\$/.test(D.report(D.program(src))),name,D.report(D.program(src)));
}
ok(run(fold(later[17][1]),5n)===5n&&run(fold(later[16][1]),5n)===10n&&run(fold(later[18][1]),5n)===8n&&run(fold(later[3][1]),2147483647n,2147483647n)===2147483647n);
{const r=D.decide('def f(a: int) -> Result[int]:\n    var g: int[=2][=3] = 1\n    return g[a][a]\n');ok(r.sites[0].verdict==='depends'&&when(r.unsafe)==='a <= -1 | a >= 2','a grid with a Result',r.sites)}
{const ways=body=>Object.fromEntries((D.decide(fold(body)).repairs||[]).map(r=>[r.how,r.lines.join()]));
 let w=ways('def f(a: u8, b: u8) -> u8:;    return a + b');ok(w.require==='require a + b <= 255'&&w.result==='-> Result[u8]'&&w.limit==='return min(a + b, 255)',w);
 w=ways('def f(a: i16, b: i16) -> int:;    let x: i8 = a - b;    return x * 2');ok(w.result==='-> Result[int]'&&w.limit==='let x: i8 = max(min(a - b, 127), 0 - 128)',w);
 w=ways('def f(a: u8, b: int) -> int:;    var x: u8 = 0;    x = a / b;    return x');ok(!w.limit&&w.result==='-> Result[int]',w);
 w=ways('def g(p: int[0..9]) -> int:;    return p;;def f(a: int) -> int:;    return g(a)');ok(!w.limit&&!w.result&&w.type==='a: int[0..9]',w);
 w=ways('def f(n: int) -> int:;    list xs = [];    if n > 0:;        append(xs, n);    let v = pop(xs);    return v');ok(w.result==='-> Result[int]',w);}
for(const end of ['',' + 7']){const c=R.check('def f(a: int[-2..5]) -> int:\n    require a >= 1\n    if a <= 1:\n        return 5\n    return f(a - 2)'+end+'\n');ok(!c.ok&&c.code==='Range','a call to itself outside the requirement',end,c)}
// A field with a range, functions that call each other, and ways to store a value that are easy to forget.
{const rec='record P:\n    a: u8\n    b: int\n';
 for(const [name,src,code] of [['a field',rec+'def g(n: int) -> P:\n    return P(n, n)\n\ndef f(n: int) -> int:\n    let p = g(n)\n    return p.a\n','Range'],['a field that is set',rec+'def f(n: int) -> int:\n    var p = P(1, 2)\n    p.a = n\n    return p.a\n','Range'],['a field with +=',rec+'def f(n: u8) -> int:\n    var p = P(n, 2)\n    p.a += 1\n    return p.b\n','Range'],
  ['calls both ways','def e(n: u8) -> int:\n    if n == 0:\n        return 1\n    return o(n - 2)\n\ndef o(n: u8) -> int:\n    if n == 0:\n        return 0\n    return e(n - 1)\n','Range'],
  ['+=','def f(n: u8) -> int:\n    var x: u8 = n\n    x += 1\n    return x\n','Range'],['a swap','def f(n: int) -> int:\n    var x: u8 = 0\n    var y = n\n    x, y = y, x\n    return x\n','Range'],
  ['+= in a loop','def f(xs: int[8]) -> int:\n    var s: u8 = 0\n    for x in xs:\n        s += x\n    return s\n','Range'],['an element','def f(n: int) -> int:\n    list xs = [n]\n    let x: u8 = xs[0]\n    return x\n','Range'],
  ['the result of a helper','def g(n: int) -> nonzero int:\n    return n\n','Nonzero'],['the lowest number','def f(a: i64) -> i64:\n    return a / (0 - 1)\n','Range']]){const r=R.check(src);ok(!r.ok&&r.code===code,name,r.code,r.message)}
 const p=accept('a field with u8',rec+'def f(n: u8) -> int:\n    let p = P(n, 2)\n    return p.a + 1\n');
 accept('calls both ways, in range','def e(n: u8) -> int:\n    if n <= 1:\n        return 1\n    return o(n - 2)\n\ndef o(n: u8) -> int:\n    if n == 0:\n        return 0\n    return e(n - 1)\n');}
{const r=D.decide('def f(a: int, b: int) -> int:\n    require b >= 1\n    if b == 0:\n        return f(a, b)\n    return a\n');ok(r.verdict==='safe'&&!/calls it again/.test(JSON.stringify(r,(k,v)=>typeof v==='bigint'?String(v):v)),'a reason about the wrong function',r.why)}
// The error of a value that does not fit is an ordinary error.
{const add=accept('a Result with a range','def add(a: u8, b: u8) -> Result[u8]:\n    return a + b\n');ok(add.errors.join()==='Overflow',add.errors);
 const src='def add(a: u8, b: u8) -> Result[u8]:\n    return a + b - 9\n',r=D.decide(src);
 ok(run(src,200n,64n)===255n&&run(src,200n,65n)==='Overflow'&&run(src,4n,4n)==='Underflow');
 ok(r.handled.map(h=>h.error+' '+when(h.unsafe)).join()==='OverflowError a + b >= 265,UnderflowError a + b <= 8',r.handled);
 refuse('a forgotten overflow',src+'\ndef f(a: u8) -> int:\n    return add(a, 9)\n','add may return an error');
 const half='def f(a: int, n: int) -> Result[int]:\n    let x: int[0..100] = (a / n)?\n    var y: u8 = 1\n    y = (x * a)?\n    return y\n';accept('? into a range',half);
 ok(run(half,9n,0n)==='DivideByZero'&&run(half,900n,3n)==='Overflow'&&run(half,-9n,3n)==='Underflow'&&run(half,30n,3n)==='Overflow'&&run(half,9n,3n)===27n);
 const arms='def f(a: u8, b: u8) -> u8:\n    match a - b:\n        ok(x: u8):\n            return x\n        err(UnderflowError):\n            return 0\n';accept('match into a range',arms);
 ok(run(arms,9n,4n)===5n&&run(arms,4n,9n)===0n&&D.decide(arms).handled.map(h=>h.how+' '+when(h.unsafe)).join()==='here b > a',D.decide(arms).handled);
 refuse('a match without the arm that is needed',arms.replace('Underflow','Overflow'),'below 0','Range');
 accept('a match with _',arms.replace('UnderflowError','_'));
 refuse('? without an error',half.replace('(a / n)?','(7)?'),'No error to propagate');
 refuse('? without a Result',half.replace('Result[int]','int'),'Propagation');}
{const src='def f(n: int) -> Result[int]:\n    list xs = [n]\n    if n > 3:\n        clear(xs)\n    let v = pop(xs)?\n    match pop(xs):\n        ok(w):\n            return w\n        err(EmptyError):\n            return v\n',r=D.decide(src);accept('pop with a Result',src);accept('a second pop',src.replace('Result[int]','int').replace('    if n > 3:\n        clear(xs)\n','').replace('pop(xs)?','pop(xs)'));
 ok(run(src,3n)===3n&&run(src,4n)==='Empty'&&r.handled.map(h=>h.how+' '+h.error+' '+when(h.unsafe)).join()==='caller EmptyError n >= 4,here EmptyError n <= 3',r.handled);}
for(const [n,src,code] of [['a snapshot stays','def f(n: int) -> int:;    list xs: int[4] = [n];    snapshot s = xs;    append(s, 1);    return n','Immutable'],
 ['a loop over a changing list','def f(n: int) -> int:;    list xs: int[4] = [n];    for x in xs:;        append(xs, x);    return n','Immutable'],
 ['a list does not leave','def f(n: int) -> int:;    list xs: int[4] = [n];    return xs','Escape'],
 ['too many at the start','def f(n: int) -> int:;    list xs: int[1] = [n, n];    return n','Capacity'],
 ['a name twice','def f(n: int) -> int:;    list n: int[4] = [];    return 1','Duplicate']]){const r=R.check(fold(src));ok(!r.ok&&r.code===code,n,r)}

// ---- Deep recursion does not run out of stack
{const src='def depth(n: int) -> int:\n    if n <= 0:\n        return 0\n    let a = depth(n - 1)\n    if a % 5 == 4:\n        return a / 2 + n % 3\n    return a + n % 5\n';
 let a=0n;for(let n=1n;n<=60000n;n++)a=a%5n===4n?a/2n+n%3n:a+n%5n;ok(run(src,60000n)===a,'deep recursion');
 // Every form with a call inside, deeper than the first calls that use the stack of the host.
 const forms='def f(n: int, m: int) -> Result[int]:\n    if n <= 0:\n        return 10 / m\n    let t = [1, 2, 3]\n    var s = 0\n    for i in range(2):\n        if i == 1 and f(n - 1, m)? > 0 - 1000:\n            s = s + 1\n    match f(n - 400, m):\n        ok(v):\n            s = s + v % 7 + t[(v % 3 + 3) % 3]\n        err(_):\n            s = 0\n    return s + n % 3\n';
 accept('forms',forms);const want=n=>{const v=n<=400n?5n:want(n-400n),s=1n+v%7n+[1n,2n,3n][Number((v%3n+3n)%3n)];return s+n%3n};
 ok(run(forms,600n,2n)===want(600n)&&run(forms,600n,0n)==='DivideByZero','forms',String(run(forms,600n,2n)),String(want(600n)));}

// and, or: each answer decides the next one, up to the top
for(const [op,odd] of [['and','n != 400'],['or','n == 400']]){
 const src='def f(n: int) -> int:\n    if n <= 0:\n        return 1\n    if f(n - 1) % 2 == 0 '+op+' '+odd+':\n        return 1\n    return 2\n';
 for(const n of [1000,1001]){let v=1;for(let i=1;i<=n;i++)v=(op==='and'?v%2===0&&i!==400:v%2===0||i===400)?1:2;ok(run(src,BigInt(n))===BigInt(v),'deep '+op,n,v)}}

// ---- One past the edge
for(const [n,src,code] of [['one past a list','def f(n: int[0..2]) -> int:;    list xs = [1, 2];    return xs[n]','OutOfBounds'],
 ['one past a list with more room','def f(n: int[0..2]) -> int:;    list xs: int[5] = [1, 2];    return xs[n]','OutOfBounds'],
 ['room is not length','def f(n: int[0..9]) -> int:;    list xs: int[10] = [1];    return xs[n]','OutOfBounds'],
 ['room is not length after append','def f(n: int[0..9], m: int) -> int:;    list xs: int[10] = [1];    for i in range(9):;        if i < m:;            append(xs, i);    return xs[n]','OutOfBounds'],
 ['room is not length after a test','def f(n: int, m: int) -> int:;    list xs: int[10] = [1];    if m > 0:;        append(xs, m);    if n >= 0 and n < 10:;        return xs[n];    return 0','OutOfBounds'],
 ['one append too many','def f(n: int) -> int:;    list xs: int[2] = [];    append(xs, 1);    append(xs, 1);    append(xs, n);    return len(xs)','Capacity'],
 ['one append too many in a loop','def f(n: int) -> int:;    list xs: int[2] = [];    for i in range(3):;        append(xs, 1);    return len(xs)','Capacity'],
 ['one append too many in one case','def f(n: int) -> int:;    list xs: int[2] = [1, 2];    if n > 0:;        append(xs, 1);    return len(xs)','Capacity'],
 ['after a handled division','def f(a: int, b: int) -> int:;    var s = 0;    match a / b:;        ok(v):;            s = 1;        err(_):;            s = 0;    return 7 / s','DivideByZero'],
 ['in the arm of a handled division','def f(a: int, b: int) -> int:;    match a / b:;        ok(v):;            return 1;        err(_):;            return 5 % b','DivideByZero']]){const r=R.check(fold(src));ok(!r.ok&&r.code===code,n,r.code)}
{const u=fold('def f(a: int[0..256]) -> Result[u8]:;    return a'),m=fold('def f(a: int[0..256]) -> int:;    match a:;        ok(v: u8):;            return v;        err(_):;            return 0 - 1');
 accept('one more than fits, for the caller',u);accept('one more than fits, here',m);ok(run(u,255n)===255n&&run(u,256n)==='Overflow'&&run(m,255n)===255n&&run(m,256n)===-1n);
 const d=fold('def f(a: int[-1..9]) -> Result[u8]:;    return a');accept('one less than fits',d);ok(run(d,0n)===0n&&run(d,-1n)==='Underflow');}

// ---- Nothing that may fail reaches a target
for(const [n,src] of [['a division',avg(sig+':')],['an index',one('return xs[i]','xs: int[8], i: int')],['a helper',mean+'def f(t: int) -> int:\n    return mean(t, 2)\n']]){
 ok(!R.run(src,[]).ok,n);ok(!R.certify(src).ok,n);ok(!from('emit.js')(src).ok,n);
 ok(!from('static.js')(src,'raptor_static',{bounds:{}}).ok,n);ok(!from('asm.js')(src,{}).ok,n);
}
ok(R.certify(avg(sig+':').replace('total / count','total / 2')).ok);

// ---- The command and the compiled program
const tmp=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'raptor-safe-'));
try{
 const cli=(...a)=>spawnSync(process.execPath,[path.join(S,'raptor'),...a],{encoding:'utf8'});
 const file=path.join(tmp,'a.rap');fs.writeFileSync(file,avg(sig+':'));
 ok(cli('safe',file).stdout===D.report(D.program(avg(sig+':')))+'\n');
 ok(cli('safe',file,'[8,0]').stdout.startsWith('UNSAFE · avg(8, 0)'));
 ok(cli('safe',file,'[8,2]').stdout.startsWith('SAFE · avg(8, 2)'));
 ok(JSON.parse(cli('safe',file,'--json').stdout).verdict==='depends');
 const stop=cli('run',file,'[8,0]');ok(stop.status!==0&&stop.stderr.includes('DivideByZeroError at line 2'),stop.stderr);
 if(!spawnSync('g++',['--version']).error){
  // An index that the program handles: a list ends at its length, and its array goes on.
  {const body=end=>fold('def f(n: int, i: int) -> '+end[0]+':;    list xs = [7, 8];    if n > 0:;        append(xs, 9);    if n > 1:;            clear(xs);'.replace('            clear','        clear')+end[1]);
   for(const [k,end] of [['Result[int]','    return xs[i]'],['int','    match xs[i]:;        ok(v):;            return v;        err(_):;            return 0 - 1'],['Result[u8]','    list ys = [i, 1];    let v = pop(ys);    let w: u8 = (xs[i]? * i * 50 + v - 1)?;    return w']].entries()){
    const file=path.join(tmp,'l'+k+'.rap'),exe=path.join(tmp,'l'+k),src=body(end);fs.writeFileSync(file,src);const b=cli('preview-native',file,exe);ok(b.status===0,b.stderr);
    for(const n of ['0','1','2'])for(const i of ['-1','0','1','2','3','99999999999999999999']){const r=spawnSync(exe,[n,i],{encoding:'utf8'}),v=R.run(src,[BigInt(n),BigInt(i)]);ok(v.ok?r.stdout.trim()===String(v.value):r.stderr.trim()===v.code.replace(/(Error)?$/,'Error'),'a list index, native',src,n,i,r.stdout,r.stderr,v.value,v.code)}
   }}
  // Only the machine proves this one: x stays odd.
  {const deep='def d(n: int) -> int:\n    if n <= 0:\n        return 0\n    return max(d(n - 1), n % 9) + 1\n',c=path.join(tmp,'d.rap'),exe=path.join(tmp,'d');fs.writeFileSync(c,deep);const b=cli('preview-native',c,exe);ok(b.status===0,b.stderr);
   const r=spawnSync(exe,['3000000'],{encoding:'utf8'});ok(r.status===0&&r.stdout.trim()==='3000001','deep native recursion',r.stdout,r.stderr)}
  const src='def f(n: int, xs: int[8], i: int) -> int:\n    var x: int = 2 * n + 1\n    var k: int = 0\n    while k < 9:\n        x = x + 2\n        k = k + 1\n    if i < 0 or i >= len(xs):\n        return 1000 / x\n    return xs[i] / x\n';
  const c=path.join(tmp,'b.rap'),exe=path.join(tmp,'b');fs.writeFileSync(c,src);
  ok(cli('preview-native',path.join(tmp,'a.rap'),exe).status!==0&&!fs.existsSync(exe));
  const b=cli('preview-native',c,exe);ok(b.status===0,b.stderr);
  for(const [a,want] of [[['-9','[60,80]','1'],'80'],[['-10','[60,80]','0'],'-60'],[['-9','[60,80]','2'],'1000'],[['-10','[]','-1'],'-1000']]){
   const r=spawnSync(exe,a,{encoding:'utf8'});ok(r.status===0&&r.stdout.trim()===want,a.join(' '),r.status,r.stdout,r.stderr);
  }
 }
}finally{fs.rmSync(tmp,{recursive:true,force:true})}

// ---- The documented examples say what the guide says
const guide=path.join(__dirname,'../SAFETY.md');
if(fs.existsSync(guide)){
 const text=fs.readFileSync(guide,'utf8');let n=0;
 for(const [,mark,src] of text.matchAll(/<!-- (accepted|refused) -->\n```raptor\n([\s\S]*?)```/g)){n++;const r=R.check(src);ok(r.ok===(mark==='accepted'),mark,src,r.message)}
 ok(n>=5,'documented examples',n);
}
console.log('PASS '+checks+' checks of division by zero, array and list bounds, overflow, underflow and deep recursion.');
