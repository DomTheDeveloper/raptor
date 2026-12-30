'use strict';
// Record types: construction, copies, fields, arguments, results and arrays of records.
const fs=require('fs'),os=require('os'),path=require('path'),cp=require('child_process'),R=require('../src/errors'),emit=require('../src/emit');
let checks=0;const jobs=[];
const bad=[];const same=(got,want,what)=>{checks++;if(got!==want)bad.push(what+"\nwanted "+want+"\ngot    "+got)};
function yes(src,...cases){
 const c=R.check(src);same(c.ok?'accepted':c.code+' '+c.message,'accepted',src);
 const e=emit(src);same(e.ok,true,src);jobs.push([src,e.code,cases]);
 for(const [args,want] of cases){const r=R.run(src,args);same(r.ok?String(r.value):r.code,String(want),src+JSON.stringify(args))}
}
const no=(src,code,part='')=>{const c=R.check(src);same(c.ok?'accepted':c.code,code,src+(c.message||''));if(part)same(c.message.includes(part),true,src+c.message)};
const def=(name,params,type,...body)=>'def '+name+'('+params+') -> '+type+':\n'+body.map(s=>'    '+s+'\n').join('');
const main=(params,...body)=>def('main',params,'int',...body);
const P='record P:\n    x: int\n    y: int\n',S=P+'record S:\n    a: P\n    b: P\n    n: int[0..9]\n';
const show='return p.x * 100 + p.y';
// Construction by position and by name, field reads and writes, copies.
yes(P+main('a: int, b: int','let p = P(a, b)',show),[[3,4],304]);
yes(P+main('a: int, b: int','let p: P = P(y=a, x=b)',show),[[3,4],403]);
yes(P+main('p: P','var q: P = p','q.x = 9','q.y += q.x','return p.x * 1000 + p.y * 100 + q.x * 10 + q.y'),[[1,2],1200+90+11],[['99999999999999999999',0],'99999999999999999999099']);
// Every new value is read before any field changes.
yes(P+main('q: P','var p: P = q','p = P(p.y, p.x)',show),[[3,4],403]);
yes(P+main('q: P','var p: P = q','p = P(p.x + p.y, p.x - p.y)',show),[[3,4],699]);
yes(S+main('q: S','var s: S = q','s.a = P(s.a.y, s.a.x)','s = S(s.b, s.a, 9 - s.n)','return s.a.x * 10000 + s.a.y * 1000 + s.b.x * 100 + s.b.y * 10 + s.n'),[[1,2,3,4,5],34214]);
// Nested records.
yes(S+main('s: S','let p = s.b','return p.y * 10 + s.a.x + s.n'),[[1,2,3,4,5],46],[[1,2,3,4,10],'InvalidError']);
yes(S+main('n: int','var s: S = S(P(1, 2), P(3, 4), 5)','s.b.x += 10','s.a = s.b',"return s.a.x * 10 + s.a.y"),[[0],134]);
no(S+main('s: S','return s.a'),'TypeMismatchError');no(S+main('s: S','return s.a.z'),'NameError','no field z');
no(S+main('s: S','return s.n.x'),'TypeMismatchError');no(S+main('n: int','let s = S(P(1, 2), 3, 4)','return s.n'),'TypeMismatchError','needs P');
// Equality.
yes(P+main('p: P, q: P','if p == q:','    return 1','if p != P(q.y, q.x) and p != P(0, 0):','    return 2','return 3'),[[1,2,1,2],1],[[1,2,2,1],3],[[1,2,3,3],2],[[0,0,1,1],3],[[1,2,1,3],2]);
yes(P+main('p: P, q: P','if not p != q:','    return 1','return 0'),[[1,2,1,2],1],[[1,2,1,3],0],[[1,2,0,2],0]);
no(S+main('s: S','if s == s.a:','    return 1','return 0'),'TypeMismatchError');no(P+main('p: P, q: P','if p < q:','    return 1','return 0'),'TypeMismatchError');
no(P+main('p: P','return p + 1'),'TypeMismatchError');
// Fields keep their ranges.
const D='record D:\n    n: int[0..9]\n    d: nonzero int\n';
yes(D+main('v: D','return 100 / v.d + v.n'),[[5,-3],-28],[[5,0],'InvalidError'],[[12,1],'InvalidError']);
yes(D+main('a: int','var v: D = D(0, 1)','v = D(min(max(a, 0), 9), a * a + 1)','return v.n + 10 / v.d'),[[7],7],[[-1],5]);
no(D+main('a: int','let v = D(a, 1)','return v.n'),'RangeError');no(D+main('a: int','return D(12, 1).n'),'RangeError');
no(D+main('a: int','return D(1, a).n'),'NonzeroError');
no(D+main('a: int','var v: D = D(1, 1)','v.n += 9','return v.n'),'RangeError');
no(D+main('a: int','if D(1, a) == D(1, 2):','    return 1','return 0'),'NonzeroError');
no(D+def('f','a: int','D','return D(a, 1)')+main('a: int','return f(a).n'),'RangeError');
no(D+def('f','v: D','int','return v.n')+main('a: int','return f(D(a, 1))'),'RangeError');
yes(D+def('f','a: int','D','return D(min(max(a, 0), 9), a * a + 2)')+main('a: int','return f(a).n + 6 / f(a).d'),[[50],9],[[-1],2]);
// Records in and out of functions.
const swap=P+def('swap','p: P','P','return P(p.y, p.x)');
yes(swap+main('p: P','let q = swap(p)','return q.x * 100 + q.y'),[[3,4],403]);
yes(swap+main('q: P','var p: P = q','p = swap(p)','p = swap(P(p.x + 1, p.y))',show),[[3,4],305]);
yes(swap+main('p: P','return swap(swap(p)).x * 10 + swap(p).x'),[[3,4],34]);
yes(swap+def('norm','p: P','int','return p.x * p.x + p.y')+main('p: P','return norm(swap(p)) - norm(p)'),[[3,4],19-13]);
yes(swap+main('q: P','var p: P = q','for i in range(5):','    p = swap(P(p.x + i, p.y))',show),[[3,4],(()=>{let x=3,y=4;for(let i=0;i<5;i++)[x,y]=[y,x+i];return x*100+y})()]);
yes(swap+main('p: P','if swap(p) == P(4, 3):','    return 1','elif swap(p).x > 0:','    return 2','return 0'),[[3,4],1],[[3,5],2],[[3,0],0]);
yes(P+def('pick','p: P, q: P','P','if p.x > q.x:','    return p','return q')+main('a: P, b: P','return pick(a, b).y'),[[1,2,3,4],4],[[5,2,3,4],2]);
no(swap+main('p: P','while swap(p).x > 0:','    return 1','return 0'),'UnsupportedError','with let');
no(swap+main('p: P','if p.x > 0 and swap(p).x > 0:','    return 1','return 0'),'UnsupportedError','with let');
no(swap+main('p: P','return swap(p.x).x'),'TypeMismatchError');no(swap+main('p: P','return swap(p, p).x'),'ArityError');
no(P+def('f','n: int','P','return n')+main('n: int','return f(n).x'),'TypeMismatchError');no(P+def('main','n: int','P','return P(n, n)'),'TypeMismatchError','entry');
no(P+def('f','p: P','P','return P(1 / p.x, 2)')+main('p: P','return f(p).x'),'DivideByZeroError');
no(P+def('f','n: int','P','if n > 0:','    return P(n, n)')+main('n: int','return f(n).x'),'MissingReturnError');
yes(swap+main('p: P','let a = swap(p)','let b = a','return a.x * 100 + b.y'),[[3,4],403]);
yes(P+main('a: P[4]','for p in a:','    if p.x > 0:','        return p.y','    else:','        return 0 - p.y','return 9'),[[[],[]],9],[[[1],[5]],5],[[[0],[5]],-5]);
yes(P+main('p: P','if p.x > 0 and P(p.y, p.x).x > 0:','    return 1','return 0'),[[1,2],1],[[1,0],0]);
no(D+main('a: int','return D(a, 1).n'),'RangeError','field n');
yes(S+def('f','n: int','S','return S(P(n, 2), P(3, 4), 5)')+main('n: int','let p = f(n).a',show),[[1],102]);
// Tail recursion on records becomes a loop.
const step=P+def('go','n: int, p: P','P','if n <= 0:','    return p','return go(n - 1, P(p.y, p.x + p.y))');
yes(step+main('n: int[0..500]','return go(n, P(0, 1)).x'),[[10],55],[[90],'2880067194370816120'],[[200],'280571172992510140037611932413038677189525']);
no(step.replace('n - 1','n')+main('n: int','return go(n, P(0, 1)).x'),'UnboundedError');
yes(P+main('p: P','if p.x <= 0:','    return p.y','return main(P(p.x - 1, p.y + p.x))'),[[4,1],11]);
// Order of effects follows the source.
const say=P+'def say(n: int) -> int:\n    ensure result == n\n    print(n)\n    return n\n'+def('mk','n: int','P','ensure result.x == n','print(n)','return P(n, n)');
for(const [body,want] of [[['let p = P(y=say(1), x=say(2))',show],'1 2'],[['return say(1) + mk(2).x + say(3)'],'1 2 3'],[['var a: P[=2] = P(0, 0)','a[say(3) - 3] = P(say(1), say(2))','return a[0].y'],'1 2 3'],
 [['var a: int[=2] = 0','a[mk(3).x - 3] = say(1)','return a[0]'],'1 3'],[['if mk(1) == mk(2) or say(3) == 3:','    return 1','return 0'],'1 2 3'],[['return P(say(1), say(2)).x'],'1 2'],[['return say(P(y=say(1), x=say(2)).x)'],'1 2 2']]){
 const src=say+main('n: int',...body),out=[],r=R.run(src,[0],{writeLine:x=>out.push(x)});same(r.ok?out.join(' '):r.code+r.message,want,src);
 const e=emit(src);same(e.ok,true,src);jobs.push([src,e.code,[[[0],want+' '+r.value]]]);
}
no(say+main('n: int','var a: P[=2] = P(0, 0)','if n > 0 and a[say(1)] == P(0, 0):','    return 1','return 0'),'UnsupportedError','with let');
// Arrays of records.
yes(P+main('i: int','require i >= 0 and i < 3','var a: P[=3] = P(1, 2)','a[i].x += 5','a[2] = P(a[i].y, a[i].x)','var s: int = 0','for p in a:','    s = s * 100 + p.x * 10 + p.y','return s'),[[0],621226],[[2],121226]);
yes(P+main('a: P[8]','var s: int = 0','for p in a:','    s = s * 10 + p.x - p.y','return s + len(a) * 1000'),[[[5,6,7],[1,1,1]],3456],[[[],[]],0],[[[5,6],[1]],'InvalidError']);
yes(P+def('sum','a: P[8]','int','var s: int = 0','for p in a:','    s += p.x * p.y','return s')+main('a: P[8]','return sum(a) + 1'),[[[1,2],[3,4]],12]);
yes(P+main('a: P[8], i: int','require i >= 0 and i < len(a)','let p = a[i]',show),[[[1,2],[3,4],1],204],[[[1,2],[3,4],2],'InvalidError']);
yes(P+main('n: int','var a: P[=2] = P(1, 0)','a[min(max(a[0].x, 0), 1)] = P(0, 7)','a[min(max(a[1].x, 0), 1)] = P(1, 8)','return a[0].y * 100 + a[1].y'),[[0],807]);
no(P+main('i: int','var a: P[=3] = P(1, 2)','return a[i].x'),'OutOfBoundsError');yes(P+main('a: P[=1]','a[0].x = 1','return a[0].x * 10 + a[0].y'),[[[5],[6]],16]);
no(P+main('i: int','var a: P[=3] = P(1, 2)','a = P(1, 2)','return 0'),'TypeMismatchError','one element');no(P+main('p: P','return p[0].x'),'TypeMismatchError');
no(D+main('n: int','var a: D[=3] = D(1, 2)','return a[0].n'),'UnsupportedError','plain integers');
// Requirements and promises about fields.
const R2='record R:\n    lo: int\n    hi: int\n',grow=R2+def('grow','r: R, by: int','R','require r.lo <= r.hi and by >= 0','ensure result.lo <= result.hi and result.hi == r.hi + by','return R(r.lo - by, r.hi + by)');
yes(grow+main('r: R','require r.lo <= r.hi','let g = grow(grow(r, 1), 2)','return 100 / (g.hi - g.lo + 1)'),[[1,4],10],[[4,1],'InvalidError']);
no(grow+main('r: R','return grow(r, 1).lo'),'RangeError');no(grow.replace('r.lo - by','r.hi + by + 1')+main('n: int','return n'),'CounterexampleError');
no(grow.replace(' and result.hi == r.hi + by','').replace('r.lo - by, r.hi + by','r.lo + by, r.hi')+main('n: int','return n'),'CounterexampleError');
yes(R2+main('r: R, x: int','require r.lo <= r.hi','ensure result >= r.lo and result <= r.hi','if x < r.lo:','    return r.lo','if x > r.hi:','    return r.hi','return x'),[[1,5,9],5],[[1,5,-9],1]);
yes(R2+main('a: int[9], x: int','var r: R = R(0, len(a))','while r.lo < r.hi:','    let m: int = (r.lo + r.hi) / 2','    if a[m] < x:','        r.lo = m + 1','    else:','        r.hi = m','return r.lo'),[[[1,3,5],4],2]);
// Declarations and names.
yes('def record(n: int) -> int:\n    return n\ndef main(record_: int) -> int:\n    let record: int = 1\n    return record + record_\n',[[4],5]);
no('class A:\n    x: int\n'+main('n: int','return n'),'SyntaxError','record A');no('struct A:\n    x: int\n'+main('n: int','return n'),'SyntaxError','record A');
no('record A:\n'+main('n: int','return n'),'SyntaxError');no('record A:\n    x: int\n','SyntaxError');no('record A:\n    a: A\n'+main('n: int','return n'),'SyntaxError','declared above');
no('record A:\n    x: int\n    x: int\n'+main('n: int','return n'),'DuplicateError');no(P+P+main('n: int','return n'),'DuplicateError');no(P+def('P','n: int','int','return n'),'DuplicateError');
no('record A:\n    x: P[3]\n'+main('n: int','return n'),'SyntaxError');no(P+'record A:\n    x: P[3]\n'+main('n: int','return n'),'UnsupportedError');
no(main('n: int','return n.x'),'TypeMismatchError');no(main('n: int','return min(a=1, b=n)'),'SyntaxError');no(main('n: int','n.x = 1','return n'),'TypeMismatchError');
no(P+main('n: int','let p = P(1)','return 0'),'ArityError','x, y');no(P+main('n: int','let p = P(x=1, x=2)','return 0'),'DuplicateError');no(P+main('n: int','let p = P(x=1, z=2)','return 0'),'NameError');
no(P+main('n: int','let p = P(1, 2)','p.x = 2','return 0'),'ImmutableError');no(P+main('p: P','p.x = 2','return 0'),'ImmutableError');no(P+main('n: int','let p = P(1, 2)','let p = 3','return 0'),'DuplicateError');
no(P+main('n: int','var p: P = 3','return 0'),'TypeMismatchError');no(P+main('p: P','let n: int = p','return 0'),'TypeMismatchError');no(P+main('p: P','print(p)','return 0'),'TypeMismatchError');
no(P+'def f(p: P) -> Result[P]:\n    return p\n'+main('n: int','return n'),'UnsupportedError');
no('record W:\n'+Array.from({length:33},(_,i)=>'    f'+i+': int\n').join('')+main('n: int','return n'),'BudgetError');
same(R.run(P+main('p: P','return p.x'),[1]).message.includes('p.x, p.y'),true,'argument names');
// A record costs nothing: separate variables give the same C++.
{
 const a=P+def('step','p: P, k: int','int','return p.x * k + p.y')+main('p: P, n: int[0..99]','var q: P = p','for i in range(9):','    q.x = step(q, i)','    q = P(q.x + 1, q.y - n)','return q.x + q.y');
 const b=def('step','px: int, py: int, k: int','int','return px * k + py')+main('px: int, py: int, n: int[0..99]','var qx: int = px','var qy: int = py','for i in range(9):','    qx = step(qx, qy, i)','    qx = qx + 1','    qy = qy - n','return qx + qy');
 same(emit(a).code,emit(b).code,'record and separate variables');
}
if(process.argv.includes('--native')){
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-rec-'));
 try{
  let at=0;const next=()=>new Promise((done,fail)=>{
   const go=()=>{const i=at++;if(i>=jobs.length)return done();const [src,code,cases]=jobs[i],f=path.join(dir,'r'+i);fs.writeFileSync(f+'.cpp',code);
    cp.execFile('g++',['-w','-std=c++17','-O1','-fsanitize=address,undefined',f+'.cpp','-lgmpxx','-lgmp','-o',f],err=>{
     if(err)return fail(err);
     try{for(const [args,want] of cases){
      const r=cp.spawnSync(f,args.map(x=>Array.isArray(x)?JSON.stringify(x):String(x)),{encoding:'utf8',env:{...process.env,ASAN_OPTIONS:'detect_leaks=0'}});
      const got=r.stdout.trim().split(/\s+/).join(' ')||r.stderr.trim();
      if(/Error$/.test(want))same(got.includes(want.slice(0,-5)),true,src+got+JSON.stringify(args));else same(got,String(want),src+JSON.stringify(args)+r.stderr);
     }}catch(e){return fail(e)}
     go();
    })};go()});
  Promise.all([next(),next(),next(),next()]).then(()=>console.log('PASS '+checks+' record checks, '+jobs.length+' native programs.'),e=>{console.error(e.message);process.exitCode=1}).finally(()=>fs.rmSync(dir,{recursive:true,force:true}));
 }catch(e){fs.rmSync(dir,{recursive:true,force:true});throw e}
}else console.log('PASS '+checks+' record checks.');
