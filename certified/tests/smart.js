'use strict';
// node smart.js [--src DIR]. Smart ints: the range of each number, how exact it is, the word smart int, and storage.
const fs=require('node:fs'),os=require('node:os'),path=require('node:path'),cp=require('node:child_process'),at=process.argv.indexOf('--src');
const D=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),from=n=>require(path.join(D,n));
const R=from('engine.js'),V=from('vm.js'),S=from('smart.js'),emit=from('emit.js'),fast=from('fast.js'),H=from('halt.js'),F=from('safety.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.map(w=>typeof w==='string'?w:JSON.stringify(w,(k,v)=>typeof v==='bigint'?String(v):v)).join(' '))};
const M='def main(n: int[0..100]) -> int:\n';
// ---- [name, source, 'place lo..hi storage' ('=' in front: exact; '~': proved only; '?' for no limit)]
const ranges=[
 ['a running total',M+'    var t = 0\n    for i in range(n):\n        t += i\n    return t',['=t 0..4950 u16','=i 0..99 u8','=main 0..4950 u16']],
 ['digits','def main(n: int[0..999999]) -> int:\n    var left = n\n    var sum = 0\n    var steps = 0\n    while left > 0:\n        sum += left % 10\n        left = left / 10\n        steps += 1\n    return sum * 10 + steps',['=left 0..999999 u32','=sum 0..54 u8','=steps 0..6 u8','=main 0..546 u16']],
 ['below zero',M+'    var t = 5\n    for i in range(n):\n        t -= 3\n    return t',['=t -295..5 i16']],
 ['both ways',M+'    var t = 0\n    for i in range(n):\n        if i % 2 == 0:\n            t += 3\n        else:\n            t -= 1\n    return t',['=t 0..101 u8']],
 ['a million trips','def main(n: int[0..1000000]) -> int:\n    var x = 0\n    for i in range(n):\n        x += i\n    return x',['x 0..499999500000 u64']],
 ['nested','def main(n: int[0..200]) -> int:\n    var c = 0\n    for r in range(n):\n        for i in range(1, 60001):\n            if (i + r) % 3 != 0:\n                c += 2\n    return c',['c 0..* u32']],
 ['the mean','def main(xs: u8[100]) -> int:\n    if len(xs) == 0:\n        return 0\n    var s = 0\n    for x in xs:\n        s += x\n    return s / len(xs)',['=s 0..25500 u16','=main 0..255 u8']],
 ['a generator','def main(seed: int[0..9], n: int[1..200000]) -> int:\n    var h = seed\n    for i in range(n):\n        h = (h * 75 + 74) % 65537\n    return h',['h 0..65536 u32']],
 ['powers','def main(n: int[0..40]) -> int:\n    var p = 1\n    for i in range(n):\n        p *= 2\n    return p',['=p 1..1099511627776 u64']],
 ['wider than a word','def main(n: int[0..100]) -> int:\n    var p = 1\n    for i in range(n):\n        p *= 2\n    return p',['=p 1..1267650600228229401496703205376 -']],
 ['no limit','def main(n: int) -> int:\n    let x = n + 1\n    return x % 10',['x ?..? -','=main -9..9 i8']],
 ['one limit','def main(n: int) -> int:\n    require n >= 5\n    let x = n * 2\n    return x',['x 10..? -']],
 ['an array of flags','def main(n: int[2..100]) -> int:\n    var no: int[=101] = 0\n    var count = 0\n    for i in range(2, n + 1):\n        if no[i] == 0:\n            count += 1\n            var j = i * i\n            while j <= n:\n                no[j] = 1\n                j += i\n    return count',['=no 0..1 u8']],
 ['elements below zero',M+'    let a = [n, 0 - n, 7]\n    return a[n % 3]',['=a -100..100 i8']],
 ['a helper','def twice(k: int[0..50]) -> int:\n    return k * 2\ndef main(n: int[0..20]) -> int:\n    let x = twice(n) + 1\n    return x',['=twice 0..100 u8']],
 ['a list',M+'    list xs: int[5] = []\n    append(xs, n)\n    append(xs, n * 2)\n    return xs[1]',['xs 0..200 u8']],
 ['a list that grows long','def main(n: int[1..9000]) -> int:\n    var a = 0\n    var b = 1\n    for i in range(n):\n        a = b\n        b = (b * 3 + 1) % 50\n    return a',['a 0..49 u8','b 0..49 u8']],
 ['a loop inside keeps its own share','def main(n: int[1..3000000]) -> int:\n    var best = 0\n    for i in range(n):\n        var left = i\n        var steps = 0\n        while left > 0:\n            left = left / 16\n            steps += 1\n        best = max(best, steps)\n    return best',['steps 0..6 u8','~best 0..6 u8']],
 // More trips than are followed one by one, and a run that takes all of them.
 ['six thousand trips','def main(n: int[1..6000]) -> int:\n    var t = 0\n    var d = 0\n    for i in range(n):\n        t += 1\n        d -= 2\n    return t',['=t 0..6000 u16','=d -12000..0 i16','=i 0..5999 u16']],
 ['six thousand trips down','def main(n: int[1..6000]) -> int:\n    var left = n\n    var t = 0\n    while left > 0:\n        left -= 1\n        t += 3\n    return t',['=t 0..18000 u16','=left 0..6000 u16']],
 ['two ways through a long loop','def main(n: int[1..6000]) -> int:\n    var t = 0\n    var d = 0\n    for i in range(n):\n        if i % 3 == 0:\n            t += 1\n            d += 2\n        else:\n            t += 2\n            d += 1\n    return t',['t 0..* u16','d 0..* u16','main 1..* u16']],
 ['late elements','def main(n: int[1..6000]) -> int:\n    var a: int[=6000] = 0\n    for i in range(6000):\n        a[i] = i\n    return a[n - 1]',['=a 0..5999 u16','=main 0..5999 u16']],
 ['early elements','def main(n: int[0..5999]) -> int:\n    var a: int[=6000] = 7\n    for i in range(6000):\n        a[i / 2] = i % 3\n    return a[5999 - n]',['=a 0..7 u8','=main 0..7 u8']],
 ['a square','def main(n: int[-9..5]) -> int:\n    let q = n * n\n    return q',['=q 0..81 u8']],
 ['a square, by its trips','def main(n: int[-9..5]) -> int:\n    var x = n\n    for i in range(3):\n        x = x / 2\n    let y = x * 7 - 1\n    let q = y * y\n    return q',['=q 1..64 u8']],
 ['a fixed count','def main(n: int[0..3]) -> int:\n    var t = 0\n    var d = 0\n    for i in range(6000):\n        t += n\n        d -= n\n    return t',['=t 0..18000 u16','=d -18000..0 i16']],
 ['names in text and comments',M+'    # var t = 9\n    print("let t = 3")\n    let t = n + 1  # t: int\n    return t',['=t 1..101 u8']],
 ['its own range stays',M+'    let t: int[0..200] = n + 1\n    return t',['=t 1..101 u8']],
];
for(const [name,src,want] of ranges){
 const r=S.find(src,{deep:true});ok(!r.error,name,r.error);
 for(const w of want){
  const [,exact,place,lo,hi,kind]=/^([=~]?)(\w+) (\S+)\.\.(\S+) (\S+)$/.exec(w),v=r.vars.find(v=>v.name===place&&v.kind!=='input');
  ok(v&&String(v.lo??'?')===lo&&(hi==='*'||String(v.hi??'?')===hi)&&(v.store??'-')===kind&&(!exact||v.exact===(exact==='=')),name,w,v);
 }
 // What it writes in is an ordinary program that means the same.
 const a=R.compile(src,{smart:false}),b=R.compile(r.source,{smart:false}),f=a.at(-1);ok(r.source.split('\n').length===src.split('\n').length,name,'lines');
 for(let i=0;i<12;i++){
  const args=f.params.map(p=>{if(p.type==='int'){const lo=p.floor??p.domain?.[0]??-9n,hi=lower(p.ceiling??p.domain?.[1]??999n,4000n);return i<2?[lo,hi][i]:lo+BigInt(i*7919)%(hi-lo+1n)}return Array.from({length:i*9},(_,k)=>BigInt(k*i*31%256))});
  const go=fns=>{let trips=0;return V.execute(fns,args,{writeLine:()=>true,trip:()=>++trips>20000})},x=go(a),y=go(b);ok((x.ok||x.code==='FuelExhausted'||x.code==='Invalid')&&x.ok===y.ok&&x.code===y.code&&x.value===y.value,name,args,x,y);
 }
}
function lower(a,b){return a<b?a:b}
// The second method also proves what the first cannot: an index that counts the trips of a loop.
for(const [size,fine] of [[7,true],[6,false]]){
 const digits='def main(n: int[0..999999]) -> int:\n    var a: int[='+size+'] = 0\n    var left = n\n    var steps = 0\n    while left > 0:\n        left = left / 10\n        steps += 1\n    return a[steps]';
 const inside='def main(n: int[1..3000000]) -> int:\n    var a: int[='+size+'] = 0\n    for i in range(n):\n        var left = i\n        var steps = 0\n        while left > 0:\n            left = left / 16\n            steps += 1\n        a[steps] = i % 9\n    return a[0]';
 // Here the index is known only after a closer look at the loop.
 const late='def main(n: int[1..3000000]) -> int:\n    var a: int[='+size+'] = 0\n    var last = 0\n    for i in range(n):\n        a[last] = i % 9\n        var left = i\n        var steps = 0\n        while left > 0:\n            left = left / 16\n            steps += 1\n        last = steps\n    return a[0]';
 for(const src of [digits,inside,late]){const r=R.check(src,{machine:false});ok(r.ok===fine&&(fine||r.code==='OutOfBounds'),'an index by trips',size,r)}
}
// Exact means that an input gets there. The report names it.
{const r=S.find(ranges[0][1],{deep:true}),v=r.vars.find(v=>v.name==='t');ok(v.reach.high==='main(100)'&&v.low===0n&&v.high===4950n,v);
 const text=S.report(r);ok(text.includes('0 to 4,950')&&text.includes('13 bits · u16')&&text.includes('exact, main(100)')&&text.includes('given'),text)}
{const r=S.find('def main(n: int) -> int:\n    let x = n\n    return x',{deep:true});ok(r.vars.every(v=>v.lo===null)&&S.report(r).includes('no limit found')&&!r.changed,r.vars)}
ok([[0n,0n,1],[0n,1n,1],[0n,255n,8],[0n,256n,9],[-1n,0n,1],[-128n,127n,8],[-129n,0n,9],[-1n,255n,9],[5n,5n,3]].every(([l,h,b])=>S.bits(l,h)===b),'bits');
ok([[0n,255n,'u8'],[0n,256n,'u16'],[-128n,127n,'i8'],[-1n,128n,'i16'],[0n,65536n,'u32'],[-1n,(1n<<31n)-1n,'i32'],[-1n,1n<<31n,'i64'],[0n,(1n<<64n)-1n,'u64'],[-1n,1n<<63n,null],[0n,1n<<64n,null]].every(([l,h,s])=>S.store(l,h)===s),'store');
// Claims about halting stay in the program, and the search does without them.
for(const [head,back,k] of [['halt def main(n: int[0..100]) -> int:','halt def main(n: int[0..100]) -> int[0..4950]:'],['somehalt def main(n: int[0..100]) -> int when n < 50:  # why: not','somehalt def main(n: int[0..100]) -> int[0..4950] when n < 50:  # why: not']]){
 const r=S.find(head+'\n    var t = 0\n    for i in range(n):\n        t += i\n    return t',{deep:true});ok(!r.error&&r.source.split('\n')[0]===back&&r.source.includes('var t: int[0..4950] = 0'),head,r.source,r.error);
 ok(R.check(r.source).ok===R.check(head+'\n    return n').ok,'claim',R.check(r.source));
}
{const r=S.find('nohalt def serve(n: int[0..9]) -> int:\n    var k = 0\n    while true:\n        k = (k + n) % 5',{deep:true});ok(!r.error&&r.source.startsWith('nohalt def serve(n: int[0..9]) -> int:')&&r.vars.find(v=>v.name==='k').hi===4n,r)}
// ---- the word: the compiler has to find a range
const word=[
 ['a total',M+'    var t: smart int = 0\n    for i in range(n):\n        t += i\n    return t',[100n],4950n],
 ['a result','def main(n: int) -> smart int:\n    return n % 7',[100n],2n],
 ['an array','def main(n: int[0..9]) -> int:\n    var x: smart int[=10] = 0\n    x[n] = 300 - n\n    return x[n]',[3n],297n],
 ['a list','def main(n: int[1..9]) -> int:\n    list xs: smart int[20] = []\n    for i in range(n):\n        append(xs, i * 7)\n    return sum(xs)',[5n],70n],
 ['type in front',M+'    smart int x = 3\n    x = n * n + x\n    return x',[3n],12n],
 ['not in a comment','def main(n: int) -> int:\n    let x = n  # not a smart int\n    let y: smart int = 3\n    return x + y',[3n],6n],
 ['still a name','def main(n: int) -> int:\n    print("a smart int is 5")  # smart int\n    let smart = 3\n    return n * smart',[3n],9n],
];
for(const [name,src,args,value] of word){const out=[],r=R.run(src,args,{writeLine:x=>{out.push(x);return true}});ok(r.ok&&r.value===value,name,r);if(name==='still a name')ok(out.join()==='a smart int is 5',out)}
const refused=[
 ['no limit','def main(n: int) -> int:\n    var t: smart int = 0\n    for i in range(n):\n        t += i\n    return t','Range',2,'No limit was found for t'],
 ['no limit, with a witness','def main(n: int) -> int:\n    let x: smart int = n\n    return x','Range',2,'It is already 1000 for main(1000)'],
 ['an input','def main(n: smart int) -> int:\n    return n','Type',1,'The caller chooses an input'],
 ['another type','def main(n: int) -> int:\n    let x: smart u8 = 3\n    return x','Type',2,'have a range already'],
 ['a field','record P:\n    x: smart int\ndef main(n: int) -> int:\n    let p = P(3)\n    return p.x','Type',2,'Write a range here'],
 ['another mistake','def main(n: int[0..9]) -> int:\n    let x: smart int = n\n    return x / n','DivideByZero',3,'divisor'],
];
for(const [name,src,code,line,text] of refused)for(const r of [R.check(src),H.decide(src),F.program(src)]){if(name==='another mistake'&&r.ok)continue;ok(!r.ok&&r.code===code&&r.line===line&&r.message.includes(text),name,r)}
{const r=H.decide(word[0][1]);ok(r.ok&&r.verdict==='halts',r.verdict)}
// ---- storage: the smallest machine type, and the same answers natively
const cells=[['int[0..255]','uint8_t'],['int[-1..127]','int8_t'],['int[0..256]','uint16_t'],['int[-200..5]','int16_t'],['int[0..70000]','uint32_t'],['int[-70000..5]','int32_t'],['int[0..18446744073709551615]','uint64_t'],['int[-1..4294967296]','int64_t']];
const ends={uint8_t:'255',int8_t:'127',uint16_t:'256',int16_t:'0 - 200',uint32_t:'70000',int32_t:'0 - 70000',uint64_t:'18446744073709551615',int64_t:'4294967296'};
const main=cells.map(([t,c],i)=>'def f'+i+'(k: int[0..9]) -> int:\n    var a: '+t+'[=10] = 0\n    a[k] = '+ends[c]+'\n    return a[k] + a[9 - k]\n').join('')+'def main(k: int[0..9]) -> int:\n    var h = 0\n'+cells.map((_,i)=>'    h = (h * 31 + f'+i+'(k)) % 1000003\n').join('')+'    return h';
const code=emit(main);ok(code.ok&&code.fast,code);
cells.forEach(([,c])=>{
 // The interval [-200,5] uses 206 codes. Its packed lane stores x + 200.
 if(c==='int16_t'){
  ok(/uint8_t w\d+\[10\]; \/\/ packed storage/.test(code.code),'biased byte');
  ok(/- uint64_t\(\(-INT64_C\(200\)\)\)/.test(code.code),'storage offset');
  ok(/std::vector<int16_t> v\d+\(10, /.test(code.code),'exact signed storage');
 }else ok(new RegExp('\\b'+c+' w\\d+\\[10\\]').test(code.code),c);
});
ok(/std::vector<uint8_t>/.test(emit('def main(n: int[0..9]) -> int:\n    var a: int[=5000] = 0\n    a[n] = 9\n    return a[4]').code),'long array');
ok(/std::vector<int64_t>/.test(emit('def main(n: int[0..9]) -> int:\n    var a: int[=5000] = 0\n    a[n] = 9\n    return a[4]',undefined,{smart:false}).code),'smart off');
const exact='def main(xs: int[10]) -> int:\n    var seen: int[=300] = 0\n    var low: int[=300] = 0\n    for x in xs:\n        let k = ((x % 300) + 300) % 300\n        seen[k] = 1\n        low[k] = 0 - k\n    var c = 0\n    for i in range(300):\n        c += seen[i] * (i + 1) + low[i]\n    return c';
{const r=emit(exact);ok(r.ok&&r.fast,'an array from outside runs on machine words');ok(/uint8_t w\d+\[38\]; \/\/ packed storage/.test(r.code)&&/int16_t w\d+\[300\]/.test(r.code),'and its helpers are small');
 const all=emit(exact,undefined,{tight:false}).code,own=all.slice(all.indexOf('static Answer raptor_run_exact('));ok(own.length<all.length&&/std::vector<uint8_t> v\d+\(300, /.test(own)&&/std::vector<int16_t> v\d+\(300, /.test(own),'exact path')}
ok(!/std::vector<uint8_t>/.test(emit('def g(ys: int[10]) -> int:\n    return ys[0]\ndef main(xs: int[=10]) -> int:\n    var a: int[=10] = 0\n    a[1] = 3\n    return g(a) + xs[0]').code||''),'an array that is passed on');
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-smart-'));
try{
 const inputs={main:[...Array(10).keys()].map(k=>[BigInt(k)]),exact:[[[1n,-1n,299n,300n,-(1n<<80n)]],[[]],[[7n,8n,9n]]]};
 const jobs=[['main',main],['exact',exact],...['a running total','digits','below zero','wider than a word','an array of flags','elements below zero','a helper'].map(n=>[n.replace(/ /g,'_'),ranges.find(r=>r[0]===n)[1]])];
 // Serial compilation keeps peak memory bounded on smaller hosts.
 for(const [name,source] of jobs){
  const file=path.join(dir,name);
  fs.writeFileSync(file+'.cpp',emit(source).code);
  cp.execFileSync('g++',['-std=c++17','-O1',file+'.cpp','-pthread','-lgmpxx','-lgmp','-o',file]);
 }
  for(const [n,s] of jobs)for(const args of inputs[n]||[[2n],[3n],[20n],...n==='a_helper'?[]:[[50n],[100n]]]){
   const r=V.execute(R.compile(s),args),o=cp.execFileSync(path.join(dir,n),args.map(a=>Array.isArray(a)?'['+a.join(',')+']':String(a)),{encoding:'utf8'}).trim();ok(r.ok&&String(r.value)===o,n,args,r,o);
  }
  // ---- the command
  const cli=(...a)=>cp.spawnSync('node',[path.join(D,'raptor'),...a],{encoding:'utf8'}),file=path.join(dir,'t.rap');fs.writeFileSync(file,ranges[0][1]);
  ok(cli('smart',file).stdout.includes('exact, main(100)'),'smart');ok(cli('smart',file,'--write').stdout.includes('var t: int[0..4950] = 0'),'--write');
  ok(JSON.parse(cli('smart',file,'--json').stdout).find(v=>v.name==='t').hi==='4950','--json');
  console.log('PASS '+checks+' checks of smart ints, '+jobs.length+' native programs.');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
