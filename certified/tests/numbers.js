'use strict';
// node numbers.js [--src DIR]. Rust numbers: imports, wrap, clamp, unlim and fit, checks, constants from a file, and machine words.
const fs=require('node:fs'),os=require('node:os'),path=require('node:path'),{spawnSync}=require('node:child_process'),at=process.argv.indexOf('--src');
const S=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),from=n=>require(path.join(S,n));
const R=from('engine.js'),V=from('vm.js'),D=from('safety.js'),bring=from('bring.js'),fast=from('fast.js'),Num=from('numbers.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.map(w=>typeof w==='string'?w:JSON.stringify(w,(k,v)=>typeof v==='bigint'?String(v):v)).join(' '))};
const run=(src,args)=>{const out=[],r=R.run(src,args,{writeLine:x=>{out.push(x);return true}});return [...out,r.ok?String(r.value):tag(r.code)].join(' ')};
const tag=c=>c.endsWith('Error')?c:c+'Error',I='from rust import ';
// ---- [name, source, [arguments, what it prints and returns]…]
const runs=[
 ['recursion',I+'u8\nhalt def f(n: int[0..1000], h: u8) -> u8:\n    if n <= 0:\n        return h\n    return f(n - 1, h * 3 + 1)\n',[[10n,7n],'243']],
 ['clamped recursion',I+'clamp u8\nhalt def f(n: int[0..1000], h: u8) -> u8:\n    if n <= 0:\n        return h\n    return f(n - 1, h + 30)\n',[[3n,7n],'97'],[[10n,7n],'255']],
 ['recursion inside',I+'u8\nhalt def f(n: int[0..1000]) -> u8:\n    if n <= 0:\n        return 1\n    return f(n - 1) * 3 + 1\n',[[10n],'253']],
 ['a Rust number counts down',I+'u32\nhalt def f(n: u32) -> u32:\n    if n == 0:\n        return 1\n    return f(n - 1) * n\n',[[13n],'1932053504'],[[5n],'120']],
 ['loop down',I+'u32\nhalt def f(n: u32) -> u32:\n    var i = n\n    var s: u32 = 0\n    while i > 0:\n        i -= 1\n        s += i * i\n    return s\n',[[70000n],'3148892776'],[[5n],'30']],
 ['loop up',I+'u32\nhalt def f(n: u32) -> u32:\n    var i: u32 = 0\n    var s: u32 = 0\n    while i < n:\n        i += 1\n        s += i\n    return s\n',[[100000n],'705082704']],
 ['list',I+'u8\nhalt def f(n: int[0..50]) -> u8:\n    list xs: int[50] = []\n    for i in range(n):\n        append(xs, u8(i * 10))\n    var s: u8 = 0\n    for x in range(len(xs)):\n        s += u8(xs[x])\n    return s\n',[[30n],'254']],
 ['array',I+'u8\nhalt def f(a: int[10]) -> u8:\n    var s: u8 = 0\n    for x in a:\n        s = s * 31 + x\n    return s\n',[[[200n,300n,-5n]],'23']],
 ['fit import',I+'fit u8\nhalt def f(a: u8) -> u8:\n    require a < 255\n    return a + 1\n',[[254n],'255']],
 ['fit in one place',I+'u8\nhalt def f(a: fit u8, b: u8) -> int:\n    let c: fit u8 = b\n    return a + c + b\n',[[250n,250n],'750']],
 ['fit takes a wrapped value',I+'u8\nhalt def f(b: u8) -> int:\n    let c: fit u8 = b + 1\n    return c\n',[[255n],'0']],
 ['cast with proof',I+'u8\nhalt def f(b: int[0..9]) -> int:\n    return fit u8(b * 2)\n',[[9n],'18']],
 ['a clock','halt def f(m: wrap int[0..59], d: int) -> int:\n    let k: wrap int[0..59] = m + d\n    return k\n',[[50n,15n],'5'],[[5n,-10n],'55']],
 ['a range not from zero','halt def f(m: wrap int[1..12], d: int) -> int:\n    let k: wrap int[1..12] = m + d\n    return k\n',[[12n,1n],'1'],[[1n,-1n],'12'],[[5n,24n],'5']],
 ['a percentage','halt def f(m: clamp int[0..100], d: int) -> clamp int[0..100]:\n    return m + d\n',[[50n,75n],'100'],[[5n,-10n],'0']],
 ['the words are still names','def wrap(flow: int, nowrap: int) -> int:\n    return flow + nowrap\nhalt def f(clamp: wrap u8) -> int:\n    var nowrap = clamp + 1\n    nowrap += 1\n    return wrap(nowrap, 1)\n',[[255n],'2']],
 ['a number without a limit',I+'u8, unlim u32\nhalt def f(a: u8, b: u32) -> int:\n    var c: unlim u8 = a\n    c += 10\n    print(c)\n    print(b * b)\n    print(unlim u8(a) + 10)\n    print(u32(a) + 10)\n    unlim int k = 7\n    return c + k - 1000\n',[[250n,1n<<70n],'260 '+(1n<<140n)+' 260 260 -733']],
 ['unlim in every place','record P:\n    a: unlim u8\nhalt def f(a: unlim int[0..3], b: unlim i8) -> unlim u16:\n    var p = P(a)\n    p.a += b\n    return p.a * 1000\n',[[-5n,1000n],'995000']],
 ['a constant without a limit',I+'unlim const TOP: u8 = 255\nhalt def f() -> int:\n    return TOP + TOP\n',[[],'510']],
 ['unlim counts to the end',I+'unlim u8\nhalt def f(n: u8) -> u8:\n    var i: u8 = 0\n    while i < n:\n        i += 7\n    return i\n',[[1000n],'1001']],
 ['wrap without an import','halt def f(m: wrap usize) -> int:\n    return m + 1\n',[[(1n<<64n)-1n],'0']],
 ['MIN / -1',I+'i32\nhalt def f(a: i32, b: i32) -> i32:\n    if b == 0:\n        return 0\n    return a / b\n',[[-(1n<<31n),-1n],'-2147483648'],[[-7n,2n],'-3']],
 ['MIN over a range of divisors',I+'i32\nhalt def f(a: i32, b: i32) -> i32:\n    return a / (-1 - (b & 7))\n',[[-(1n<<31n),0n],'-2147483648'],[[17n,3n],'-4']],
 ['two names for one type',I+'u8, clamp u8 as level\nhalt def f(a: u8, b: level) -> int:\n    print(a + 10)\n    return b + 10\n',[[250n,250n],'4 255']],
 ['two kinds are exact together',I+'u8, i8\nhalt def f(a: u8, b: i8) -> int:\n    return a * b\n',[[250n,-100n],'-25000']],
 ['int takes no part',I+'u8\nhalt def f(a: u8, b: int) -> int:\n    return a + b\n',[[250n,100n],'350']],
 ['int leaves the type',I+'u8\nhalt def f(a: u8) -> int:\n    return int(a) + 10\n',[[250n],'260']],
 ['every step wraps',I+'u8\nhalt def f(a: u8, b: u8) -> int:\n    return (a + b) / 2\n',[[200n,100n],'22']],
 ['a literal that does not fit',I+'u8\nhalt def f(a: u8) -> int:\n    return a + 300\n',[[2n],'302']],
 ['typed constant',I+'u8\nconst K: u8 = 200\nhalt def f(a: int) -> int:\n    return K + K\n',[[0n],'144']],
 ['ends of a type',I+'i16, clamp i16 as s\nhalt def f(a: int) -> int:\n    print(i16.MAX + 1)\n    print(i16.MIN - 1)\n    return s.MAX + 1\n',[[0n],'-32768 32767 32767']],
 ['checked return',I+'u8\ndef f(a: u8, b: u8) -> Result[u8]:\n    return (a + b)?\n',[[200n,55n],'255'],[[200n,56n],'OverflowError']],
 ['checked let',I+'u8\ndef f(a: u8, b: u8) -> Result[int]:\n    let c = (a - b)?\n    return c\n',[[2n,1n],'1'],[[2n,6n],'UnderflowError']],
 ['checked cast',I+'u8\ndef f(a: int) -> Result[int]:\n    let c = u8(a)?\n    return c + 250\n',[[2n],'252'],[[256n],'OverflowError']],
 ['both arms',I+'i8\ndef f(n: i8, d: int) -> int:\n    match i8(int(n) + d):\n        ok(x):\n            return x\n        err(Overflow):\n            return 1000\n        err(Underflow):\n            return -1000\n',[[100n,27n],'127'],[[100n,28n],'1000'],[[-100n,-29n],'-1000']],
 ['an arm that always runs',I+'i8\ndef f(n: i8) -> int:\n    match i8(int(n) - 1000):\n        ok(x):\n            return x\n        err(Overflow):\n            return 1\n        err(Underflow):\n            return 2\n',[[5n],'2']],
 ['proof about a wrapped value',I+'u32\nhalt def f(a: u32) -> u32:\n    require a < 1000\n    ensure result == a * a + 1\n    return a * a + 1\n',[[30n],'901']],
 ['index by a wrapped number',I+'u8\nhalt def f(t: int[=256], a: u8, b: u8) -> int:\n    return t[a ** 2 + b]\n',[[Array.from({length:256},(_,i)=>BigInt(i)),20n,9n],'153']],
 ['mask and shift',I+'u32\nhalt def f(a: u32) -> u32:\n    return (a & 255) * 16777216 + (a >> 8)\n',[[0x12345678n],'2014458966']],
 ['fields',I+'u8\nrecord P:\n    r: u8\n    g: clamp u8\nhalt def f(a: int) -> int:\n    var p = P(a, a)\n    p.r += 10\n    p.g += 10\n    print(p.r)\n    return p.g\n',[[250n],'4 255'],[[300n],'54 255']],
 ['magnitude',I+'i8, clamp i8 as s\nhalt def f(a: i8, b: s) -> int:\n    print(abs(a))\n    return abs(b)\n',[[-128n,-128n],'-128 127'],[[-5n,-5n],'5 5']],
 ['constant line',I+'const N: u8 = 250, clamp const T: u8 = 250\nhalt def f(a: int[0..9]) -> int:\n    print(N + 10)\n    return T + 10\n',[[0n],'4 255']],
 ['forever',I+'u8\ndef f(a: u8) -> int:\n    var i = a\n    for k in range(1000):\n        i += 7\n    return i\n',[[3n],'91']],
];
for(const [name,src,...cases] of runs)for(const [args,want] of cases)ok(run(src,args)===want,name,args,run(src,args),want);
// ---- What is refused: [name, source, code, part of the message]
const no=[
 ['fit import',I+'fit u8\nhalt def f(a: u8) -> u8:\n    return a + 1\n','RangeError','a >= 255'],
 ['fit place',I+'u8\nhalt def f(b: u8) -> int:\n    let c: fit u8 = int(b) + 1\n    return c\n','RangeError','b >= 255'],
 ['fit cast',I+'u8\nhalt def f(b: int) -> int:\n    return fit u8(b)\n','RangeError','fit u8(b)'],
 ['Raptor number','halt def f(b: u8) -> u8:\n    return b + 1\n','RangeError','b >= 255'],
 ['a step that can jump over zero',I+'u32\nhalt def f(n: u32) -> u32:\n    var i = n\n    while i != 0:\n        i -= 2\n    return i\n','UnboundedError',''],
 ['a loop that wraps never ends',I+'u8\nhalt def f(n: u8) -> u8:\n    var i = n\n    while i >= 0:\n        i += 1\n    return i\n','',''],
 ['unlim has no last value',I+'unlim u8\nhalt def f() -> int:\n    return u8.MAX\n','SyntaxError','u8 is unlim here, so it has no largest value.'],
 ['unlim into a fit',I+'unlim u8\nhalt def f(a: u8) -> fit u8:\n    return a\n','RangeError','above 255 or below 0'],
 ['a name before this one',I+'nowrap u8\nhalt def f(a: u8) -> int:\n    return a\n','SyntaxError','nowrap is now called fit.'],
 ['an older word',I+'noflow u8\nhalt def f(a: u8) -> int:\n    return a\n','SyntaxError','noflow is now called fit. Write fit u8.'],
 ['an older word in a type','halt def f(m: flow int[0..9]) -> int:\n    return m\n','SyntaxError','flow is now called wrap.'],
 ['int has no size','halt def f(m: wrap int) -> int:\n    return m\n','NoModulusError','no size'],
 ['usize needs the import','halt def f(m: usize) -> int:\n    return m\n','SyntaxError','from rust import usize'],
 ['zero',I+'i32\nhalt def f(a: i32, b: i32) -> i32:\n    return a / b\n','DivideByZeroError','b == 0'],
 ['zero has no magnitude',I+'i8\nhalt def f(a: i8) -> int:\n    return 10 / abs(a)\n','DivideByZeroError','a == 0'],
 ['magnitude of any number','halt def f(a: int) -> int:\n    return 10 / abs(a)\n','DivideByZeroError','a == 0'],
 ['zero after a wrap',I+'u8\nhalt def f(a: u8) -> int:\n    require a >= 200\n    return 10 / (int(a + 100) - 44)\n','DivideByZeroError','a <= 200'],
 ['taken name',I+'u8\nhalt def f(u8: int) -> int:\n    return u8\n','SyntaxError','number type'],
 ['twice',I+'u8, clamp u8\nhalt def f(a: u8) -> int:\n    return a\n','DuplicateError','already imported'],
 ['float',I+'f64\nhalt def f(a: int) -> int:\n    return a\n','SyntaxError','integer type'],
 ['late','const A = 1\n'+I+'u8\nhalt def f(a: int) -> int:\n    return a\n','SyntaxError','at the top'],
 ['constant',I+'u8\nconst K: u8 = 300\nhalt def f(a: int) -> int:\n    return K\n','RangeError','0 to 255'],
 ['array of them',I+'u8\nhalt def f(a: u8[=10]) -> int:\n    var b = a\n    b[0] = u8.MAX + 1\n    return fit u8(int(b[0]) + 255)\n','RangeError','above 255'],
 ['a + 1 > a',I+'u8\nhalt def f(a: u8) -> int:\n    assert a + 1 > a\n    return a\n','AssertionError',''],
 ['a wrapped index',I+'usize\nhalt def f(t: int[100], i: usize) -> int:\n    if i - 1 < len(t):\n        return t[i]\n    return 0\n','OutOfBoundsError','i >= 1'],
 ['file','from "a.rs" import K\nhalt def f(a: int) -> int:\n    return K\n','ImportError','command line'],
];
for(const [name,src,code,part] of no){const r=R.check(src);ok(!r.ok&&(!code||tag(r.code)===code)&&r.message.includes(part),name,r)}
// ---- Every pair of 8-bit numbers, against the arithmetic of this machine
for(const [t,as] of [['u8',x=>x&255],['i8',x=>x<<24>>24]])for(const how of ['wrap','clamp']){
 const [lo,hi]=Num.range(t).map(Number),to=how==='wrap'?as:x=>Math.min(Math.max(x,lo),hi);
 for(const [op,f] of [['+',(a,b)=>a+b],['-',(a,b)=>a-b],['*',(a,b)=>a*b]]){
  const fns=R.compile(I+how+' '+t+'\nhalt def f(a: '+t+', b: '+t+') -> '+t+':\n    return a '+op+' b\n');let wrong=null;
  for(let a=lo;a<=hi;a+=3)for(let b=lo;b<=hi;b+=5)if(Number(V.execute(fns,[BigInt(a),BigInt(b)]).value)!==to(f(a,b)))wrong=[a,b];
  ok(!wrong,how,t,op,wrong);
 }
}
// ---- The three answers of the safety report
const site=(src,line)=>{const r=D.decide(src);ok(r.ok&&r.verdict==='safe',src,r);return r.handled.find(s=>s.line===line)};
const three=(how,n)=>I+how+' u8\ndef f(a: u8) -> int:\n    '+n+'\n';
for(const [how,words] of [['wrap',['NEVER WRAPS','MAY WRAP','ALWAYS WRAPS']],['clamp',['NEVER CLAMPED','MAY BE CLAMPED','ALWAYS CLAMPED']]]){
 let s=site(I+how+' u8\ndef f(a: u8) -> int:\n    if a > 9:\n        return 0\n    return a * 20\n',5);ok(s.tag===words[0]&&s.exact,s);
 s=site(three(how,'return a + 10'),3);ok(s.tag===words[1]&&s.exact&&D.merge(s.unsafe)[0].when==='a >= 246',s);
 s=site(three(how,'return a - 10'),3);ok(s.tag===words[1]&&s.exact&&D.merge(s.unsafe)[0].when==='a <= 9',s);
 s=site(three(how,'return u8(int(a) + 256)'),3);ok(s.tag===words[2]&&s.exact,s);
 s=site(I+how+' u8\ndef f(a: u8, b: u8) -> int:\n    return a + b\n',3);ok(s.tag===words[1]&&(s.exact||s.shown),s);
}
// A counter that never leaves its type needs no wrap at all in the compiled program.
const calm=R.compile(runs.find(r=>r[0]==='loop down')[1]),step=JSON.stringify(calm.map(f=>f.body),(k,v)=>typeof v==='bigint'?String(v):v);
ok((step.match(/"wraps":true/g)||[]).length===2,'one wrap for the square and one for the sum',(step.match(/"wraps":true/g)||[]).length);
// ---- Constants from a Rust file
const w=fs.mkdtempSync(path.join(os.tmpdir(),'numbers-'));
try{
 fs.writeFileSync(w+'/a.rs',`//! const FAKE: u8 = 9;
pub const LEN: usize = 1 << 12;
/* const LEN: usize = 5; /* nested */ const LEN: usize = 6; */
pub(crate) const SEED: u32 = 0x9E37_79B9;
const LOW: i8 = -128;
const NAME: &str = "const SEED: u32 = 1; \\" const SEED: u32 = 2;";
const RAW: &str = r#"const SEED: u32 = 3; " "#;
const Q: char = '"'; const AFTER: u16 = !0xFF00;
pub const HALF: u32 = SEED / 2 + (u32::MAX >> 1) % 7;
const BIG: u64 = 10_000_000_000_000_000_000u64;
const AS: u8 = SEED as u8;
const TOP: u8 = 1 << 7 | 3 ^ 1 & 5; const MIX: u8 = 1 << 2 + 1; const OWN: i8 = -1 << 3u32;
const TWICE: u8 = 1; const TWICE: u8 = 2;
const CALL: u8 = f(3); const LOOP: u8 = LOOP + 1; const BAD: u8 = 200 + 100; const SIGN: u8 = 1 - 2;
const FLOAT: u32 = 1.5 as u32; const OTHER: u32 = LEN; const CAST: i64 = -(3 * 4) as i64; const SHIFT: u8 = 1 << 8;
`);
 const get=what=>bring('from "a.rs" import '+what+'\nhalt def f() -> int:\n    return 0\n',w+'/x.rap').split('\n')[0].replace('from rust import ','');
 for(const [name,want] of [['LEN','usize = 4096'],['SEED','u32 = 2654435769'],['LOW','i8 = -128'],['AFTER','u16 = 255'],['HALF','u32 = 1327217885'],['BIG','u64 = 10000000000000000000'],['AS','u8 = 185'],['TOP','u8 = 130'],['MIX','u8 = 8'],['OWN','i8 = -8']])ok(get(name)==='const '+name+': '+want,name,get(name));
 ok(get('fit SEED as s, clamp LOW')==='fit const s: u32 = 2654435769, clamp const LOW: i8 = -128',get('fit SEED as s, clamp LOW'));
 for(const name of ['FAKE','TWICE','CALL','LOOP','BAD','SIGN','FLOAT','OTHER','CAST','SHIFT','NOPE','NAME']){let e;try{get(name)}catch(x){e=x}ok(e?.diagnostic&&e.code==='Import'&&e.line===1,name,e?.message||'accepted')}
 // Rust agrees with every constant that is read here.
 if(!spawnSync('rustc',['--version']).error){
  const names=['LEN','SEED','LOW','AFTER','HALF','BIG','AS','TOP','MIX','OWN'];
  fs.writeFileSync(w+'/m.rs',fs.readFileSync(w+'/a.rs','utf8').replace(/^const TWICE[^]*$/m,'')+'fn main(){'+names.map(n=>'println!("{}",'+n+');').join('')+'}\n');
  const c=spawnSync('rustc',['-A','warnings','-o',w+'/m',w+'/m.rs'],{encoding:'utf8'});ok(!c.status,c.stderr);
  const lines=spawnSync(w+'/m',{encoding:'utf8'}).stdout.trim().split('\n');names.forEach((n,i)=>ok(get(n).endsWith(' = '+lines[i]),n,lines[i]));
 }
 // ---- Machine words: every operation at the ends of 64 bits, under the sanitizers
 const M=1n<<64n,H=1n<<63n,parts=[],calls=[],wants=[];let id=0;
 const word=v=>v>=H?v+'ull':v===-H?'INT64_MIN':v+'ll';
 for(const t of ['u64','i64','u32','i8'])for(const how of ['wrap','clamp'])for(const op of ['+','-','*','/','%']){
  const [lo,hi]=Num.range(t),name='w'+id++,flat='/%'.includes(op),fns=R.compile(I+how+' '+t+'\nhalt def '+name+'(a: '+t+', b: '+t+') -> '+t+':\n'+(flat?'    if b == 0:\n        return 0\n':'')+'    return a '+op+' b\n');
  const code=fast(fns,'raptor_'+name);ok(code,how,t,op,'has no machine words');parts.push(code);
  const at=[lo,lo+1n,lo/2n,-2n,-1n,0n,1n,2n,3n,hi/2n,hi/2n+1n,hi-1n,hi].filter((v,i,a)=>v>=lo&&v<=hi&&a.indexOf(v)===i);
  for(const a of at)for(const b of at){
   const x=flat?b?op==='/'?a/b:a%b:0n:op==='+'?a+b:op==='-'?a-b:a*b,n=hi-lo+1n;
   wants.push(how==='clamp'?x<lo?lo:x>hi?hi:x:((x-lo)%n+n)%n+lo);calls.push('one<'+(t==='u64'?'uint64_t':'int64_t')+'>(raptor_'+name+'_try, '+word(a)+', '+word(b)+');');
  }
 }
 // u64 next to i64: exact, and compared by value.
 const low=x=>((x%M)+M)%M,mixed=[['less','int','    if a < b:\n        return 1\n    return 0\n',(a,b)=>a<b?1n:0n],['atleast','int','    if b >= a:\n        return 1\n    return 0\n',(a,b)=>b>=a?1n:0n],
  ['larger','u64','    return max(a, b)\n',(a,b)=>a>b?a:b],['smaller','i64','    return min(a, b)\n',(a,b)=>a<b?a:b],['sum','u64','    return wrap u64(a + b)\n',(a,b)=>low(a+b)],['scaled','u64','    return wrap u64(a * b)\n',(a,b)=>low(a*b)],
  ['part','u64','    if b <= 0:\n        return 0\n    return a / b\n',(a,b)=>b<=0n?0n:a/b],['halves','i64','    return b >> 1\n',(a,b)=>b>>1n],['shifted','i64','    return (b >> 63) + (b >> 7)\n',(a,b)=>(b>>63n)+(b>>7n)],['lowest','i64','    return (b & 4095) + (a & 15)\n',(a,b)=>(b&4095n)+(a&15n)],['rest','i64','    if b <= 0:\n        return 0\n    return a % b\n',(a,b)=>b<=0n?0n:a%b]];
 for(const [name,type,body,f] of mixed){
  const fns=R.compile(I+'u64, i64\nhalt def '+name+'(a: u64, b: i64) -> '+type+':\n'+body),code=fast(fns,'raptor_'+name);ok(code,name,'has no machine words');parts.push(code);
  for(const a of [0n,1n,5n,H-1n,H,H+1n,M-1n])for(const b of [-H,-H+1n,-1n,0n,1n,7n,H-1n]){wants.push(f(a,b));calls.push('two<'+(type==='u64'?'uint64_t':'int64_t')+'>(raptor_'+name+'_try, '+word(a)+', '+word(b)+');')}
 }
 fs.writeFileSync(w+'/w.cpp',parts.join('\n')+'\n#include <iostream>\ntemplate<class T,class F> void one(F f, T a, T b){ T r; if (f(a, b, &r)) std::cout << r << "\\n"; else std::cout << "again\\n"; }\ntemplate<class T,class F> void two(F f, uint64_t a, int64_t b){ T r; if (f(a, b, &r)) std::cout << r << "\\n"; else std::cout << "again\\n"; }\nint main(){\n'+calls.join('\n')+'\n}\n');
 const g=spawnSync('g++',['-std=c++17','-w','-fsanitize=address,undefined','-fno-sanitize-recover=all',w+'/w.cpp','-o',w+'/w'],{encoding:'utf8'});ok(!g.status,g.stderr.slice(0,2000));
 const r=spawnSync(w+'/w',{encoding:'utf8',env:{...process.env,ASAN_OPTIONS:'detect_leaks=0'}}),lines=r.stdout.trim().split('\n');ok(!r.status,r.stderr.slice(0,1500));
 // MIN / -1 on 64 bits starts again with exact numbers, and so does a quotient of both kinds of 64 bits that needs all of them.
 let again=0;wants.forEach((x,i)=>{if(lines[i]==='again'&&(/one.*INT64_MIN, -1ll\)/.test(calls[i])||/_part_/.test(calls[i])&&x>=H))again++;else ok(lines[i]===String(x),calls[i],lines[i],x)});
 ok(again===7,again+' operations left the machine words');
 // The command reads the file and runs the same program.
 fs.writeFileSync(w+'/use.rap','from rust import u32\nfrom "a.rs" import SEED, fit LEN as len_\nhalt def main(x: u32) -> u32:\n    print(len_ * 2)\n    return (x + SEED) * SEED\n');
 const cli=(...a)=>spawnSync('node',[path.join(S,'raptor'),...a],{encoding:'utf8'});
 ok(cli('run',w+'/use.rap','[1]').stdout==='8192\n2174083434\n',cli('run',w+'/use.rap','[1]'));
 const b=cli('preview-native',w+'/use.rap',w+'/use');ok(!b.status,b.stderr);ok(spawnSync(w+'/use',['1'],{encoding:'utf8'}).stdout==='8192\n2174083434\n');
}finally{fs.rmSync(w,{recursive:true,force:true})}
console.log('PASS '+checks+' checks of Rust numbers: wrap, clamp, unlim, fit, casts, constants from a file and machine words.');
