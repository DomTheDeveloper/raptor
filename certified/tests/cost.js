'use strict';
// node cost.js [--src DIR]. Claims about time and space: what is proved, what is refused, and what real runs take.
const fs=require('node:fs'),path=require('node:path'),at=process.argv.indexOf('--src');
const D=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),from=n=>require(path.join(D,n));
const R=from('engine.js'),V=from('vm.js'),C=from('cost.js'),S=from('smart.js'),H=from('halt.js'),F=from('safety.js'),emit=from('emit.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.map(w=>typeof w==='string'?w:JSON.stringify(w,(k,v)=>typeof v==='bigint'?String(v):v)).join(' '))};
const N='def f(n: int) -> int:\n',split='    let mid = lo + (hi - lo) / 2\n',L='def f(lo: int, hi: int) -> int:\n';
const work='    var t = 0\n    for i in range(n):\n        t += i % 7\n';
// ---- [name, source, time, space, inputs that come close, at least this share of the steps]
const known=[
 ['constant',N+'    return n * 2 + 1','O(1)','O(1)',[[9n]],.7],
 ['one loop',N+work+'    return t','O(n)','O(1)',[[500n]],.7],
 ['a square',N+'    var t = 0\n    for i in range(n):\n        for j in range(n):\n            t += i\n    return t','O(n^2)','O(1)',[[60n]],.7],
 ['a triangle',N+'    var t = 0\n    for i in range(n):\n        for j in range(i):\n            t += i\n    return t','O(n^2)','O(1)',[[60n]],.3],
 ['halving',N+'    var x = n\n    var t = 0\n    while x > 0:\n        x = x / 2\n        t += 1\n    return t','O(log n)','O(1)',[[1023n],[1n]],.9],
 ['thirds',N+'    var x = n\n    var t = 0\n    while x > 0:\n        x = x * 2 / 3\n        t += 1\n    return t','O(log n)','O(1)',[[1023n]],.4],
 ['doubling',N+'    var x = 1\n    while x < n:\n        x = x * 2\n    return x','O(log n)','O(1)',[[1025n]],.7],
 ['steps of three',N+'    var x = n\n    var t = 0\n    while x > 0:\n        x -= 3\n        t += 1\n    return t','O(n)','O(1)',[[1000n]],.3],
 ['a root',N+'    var i = 0\n    while i * i <= n:\n        i += 1\n    return i','O(sqrt(n))','O(1)',[[99999n]],.8],
 ['a harmonic sum','def f(n: int) -> int:\n    var t = 0\n    for i in range(1, n):\n        var j = 0\n        while j < n:\n            j += i\n            t += 1\n    return t','O(n log n)','O(1)',[[500n]],.3],
 ['a shrinking sum',N+'    var m = n\n    var t = 0\n    while m > 0:\n        for i in range(m):\n            t += i % 5\n        m = m / 2\n    return t','O(n)','O(1)',[[1023n]],.7],
 ['a loop that shares its counter',N+'    var h = 0\n    var t = 0\n    for i in range(n):\n        h += 1\n        while h > 0 and i % 4 == 0:\n            h -= 1\n            t += 1\n    return t','O(n)','O(1)',[[400n]],.7],
 ['two pointers','def f(n: int) -> int:\n    var a = 0\n    var b = n\n    var t = 0\n    while a < b:\n        while a < b and a % 3 != 0:\n            a += 1\n        a += 1\n        b -= 1\n        t += 1\n    return t','O(n)','O(1)',[[300n]],.2],
 ['two inputs','def f(n: int, m: int) -> int:\n    var t = 0\n    for i in range(n):\n        for j in range(m):\n            t += 1\n    return t','O(m * n)','O(1)',[[40n,40n],[90n,3n]],.7],
 ['one after the other','def f(n: int, m: int) -> int:\n    var t = 0\n    for i in range(n):\n        t += 1\n    for j in range(m):\n        t += 1\n    return t','O(m + n)','O(1)',[[90n,30n]],.7],
 ['an array','def f(a: int[500]) -> int:\n    var t = 0\n    for x in a:\n        t += x\n    return t','O(len(a))','O(1)',[[Array(300).fill(5n)]],.9],
 ['a remainder chain','def f(a: int, b: int) -> int:\n    require a >= 0 and b >= 0\n    var x = a\n    var y = b\n    while y > 0:\n        let r = x % y\n        x = y\n        y = r\n    return x','O(log b)','O(1)',[[2584n,1597n]],.2],
 ['a helper','def g(k: int) -> int:\n    var t = 0\n    for i in range(k):\n        t += 1\n    return t\ndef f(n: int) -> int:\n    var s = 0\n    for i in range(n):\n        s += g(i)\n    return s','O(n^2)','O(1)',[[50n]],.3],
 ['a call for each level',N+'    if n <= 0:\n        return 0\n    return max(f(n - 1), n) + 1','O(n)','O(1)',[[200n]],.3],
 ['large numbers',N+'    var x = 1\n    for i in range(n):\n        x = x * 2\n    return x','O(n^2 / log n)','O(n / log n)',[[3000n]],.001],
 ['a factorial',N+'    if n <= 1:\n        return 1\n    return n * f(n - 1)','O(n^2)','O(n)',[[300n]],.001],
 ['a loop inside that may not run','def f(n: int, m: int) -> int:\n    var s = 1\n    var y = 0\n    for i in range(n):\n        s += s\n        while y < i and s < m:\n            s += 1\n            y += 1\n    return s','O(n^2 / log n)','O(n / log n)',[[2000n,1n]],.0001],
 ['work on the other side',N+'    var t = 0\n    if n % 2 == 0:\n        t += 1\n    else:\n        for i in range(n):\n            t += i\n    return t','O(n)','O(1)',[[501n]],.9],
 ['calls on the other side','def f(n: int, k: int) -> int:\n    if n < 1:\n        return k % 7\n    if k % 2 == 0:\n        return 3\n    else:\n        return max(f(n - 1, k), f(n - 1, k + 2))','O(2^n)','O(n)',[[8n,1n]],.1],
 ['six n in steps of three',N+'    var x = 6 * n\n    var t = 0\n    while x > 0:\n        x -= 3\n        t += 1\n    return t','O(n)','O(1)',[[500n]],.9],
 ['a new outer number, an old step','def f(n: int) -> int:\n    var t = 0\n    for i in range(1, n):\n        for j in range(n):\n            t += 1\n    return t','O(n^2)','O(1)',[[40n]],.7],
 ['halves or one less',N+'    var x = n\n    var t = 0\n    while x > 0:\n        if x % 1000 == 999:\n            x = x / 2\n        else:\n            x -= 1\n        t += 1\n    return t','O(log n)','O(1)',[[900n]],.05],
 ['two halves and a loop','def f(n: int, k: int) -> int:\n    if n < 1:\n        return k % 7\n'+work+'    return (f(n / 2, k) + f(n / 2, k + 1) + t) % 1000','O(n log n)','O(log n)',[[256n,1n]],.1],
 ['a tree with any split',L+'    if hi - lo < 2:\n        return lo % 97\n    let p = lo + 1 + lo * lo % (hi - lo - 1)\n    return max(f(lo, p), f(p, hi))','O(hi - lo)','O(hi - lo)',[[0n,100n],[10n,40n]],.1],
 ['a result that adds up','def g(n: int, k: int) -> int:\n    if n < 1:\n        return 1\n    return g(n / 2, k) + g(n / 2, k + 1) + n\ndef f(n: int) -> int:\n    var t = 0\n    for i in range(g(n, 1)):\n        t += 1\n    return t','O(n log n)','O(log n)',[[256n]],.1],
 ['a result that is used twice','def g(n: int) -> int:\n    if n < 1:\n        return 1\n    let a = g(n / 2)\n    return a + a + n\ndef f(n: int) -> int:\n    var t = 0\n    for i in range(g(n)):\n        t += 1\n    return t','O(n log n)','O(log n)',[[256n]],.1],
 ['twice a result','def g(n: int) -> int:\n    if n < 1:\n        return 1\n    return 2 * g(n / 2) + n\ndef f(n: int) -> int:\n    var t = 0\n    for i in range(g(n)):\n        t += 1\n    return t','O(n log n)','O(log n)',[[256n]],.1],
 ['calls in a loop','def f(n: int, k: int) -> int:\n    if n < 1:\n        return k % 7\n'+work+'    for i in range(4):\n        t += f(n / 2, k + i)\n    return t % 1000','O(n^2)','O(log n)',[[32n,1n]],.1],
 ['a half and one less','def f(n: int, k: int) -> int:\n    if n < 1:\n        return k % 7\n    return max(f(n / 2, k), f(n - 1, k + 1))','O(2^n)','O(n)',[[14n,1n]],.0001],
 ['a counter that starts again',N+'    var h = 0\n    var t = 0\n    for i in range(n):\n        if i % 2 == 0:\n            h = n\n        while h > 0:\n            h -= 1\n            t += 1\n    return t','O(n^2)','O(1)',[[60n]],.4],
 ['seven halves and a square','def f(n: int) -> int:\n    if n < 1:\n        return 0\n    var t = 0\n    for i in range(n):\n        for j in range(n):\n            t += 1\n    return ('+'f(n / 2) + '.repeat(7)+'t) % 1000','O(n^2.808)','O(log n)',[[16n]],.02],
 ['a long last trip',N+'    var h = 0\n    for i in range(n):\n        if i % 41 == 40:\n            if n % 2 == 0:\n                h = n * n - 1\n            while h < n * n:\n                h += 1\n            return h\n    return h','O(n^2)','O(1)',[[61n]],.4],
 ['variables that get long',N+'    let p = n ** 40\n'+Array.from({length:60},(_,i)=>'    var v'+i+' = 1\n').join('')+'    if n > 5:\n'+Array.from({length:60},(_,i)=>'        v'+i+' = p\n').join('')+'    return v7 % 7','O(1)','O(1)',[[1n<<4000n]],.5],
 ['long factors',N+'    let x = n ** 40\n    var t = 0\n    for i in range(50):\n        t += x * x % 7\n    return t','O(1)','O(1)',[[1n<<4000n]],.5],
 ['long output',N+'    let x = n ** 40\n    for i in range(50):\n        print(x)\n    return 1','O(1)','O(1)',[[1n<<4000n]],.5],
 // Divide and conquer: the three cases of the Master Theorem, and shares that differ.
 ['merge sort',L+'    if hi - lo < 2:\n        return 0\n'+split+'    let a = f(lo, mid)\n    let b = f(mid, hi)\n    var t = 0\n    for i in range(lo, hi):\n        t += 1\n    return a + b + t','O((hi - lo) log (hi - lo))','O(log (hi - lo))',[[0n,512n],[7n,300n]],.2],
 ['a tree',L+'    if hi - lo <= 1:\n        return lo % 97\n    let mid = (lo + hi) / 2\n    return max(f(lo, mid), f(mid, hi))','O(hi - lo)','O(log (hi - lo))',[[0n,512n]],.14],
 ['any split',L+'    if hi - lo < 2:\n        return 0\n    let p = lo + lo * lo % (hi - lo)\n    var t = 0\n    for i in range(lo, hi):\n        t += 1\n    return max(f(lo, p), f(p + 1, hi)) + t','O((hi - lo)^2)','O(hi - lo)',[[0n,100n],[10n,40n]],.1],
 ['three halves','def f(n: int, k: int) -> int:\n    if n < 1:\n        return k % 7\n'+work+'    return (f(n / 2, k) + f(n / 2, k + 1) + f(n / 2, k + 2) + t) % 1000','O(n^1.585)','O(log n)',[[128n,1n]],.2],
 ['two halves and a square','def f(n: int, k: int) -> int:\n    if n < 1:\n        return k % 7\n    var t = 0\n    for i in range(n):\n        for j in range(n):\n            t += 1\n    return (f(n / 2, k) + f(n / 2, k + 1) + t) % 1000','O(n^2)','O(log n)',[[64n,1n]],.2],
 ['one half',N+'    if n < 1:\n        return 0\n'+work+'    return (f(n / 2) + t) % 1000','O(n)','O(log n)',[[1023n]],.4],
 ['two of n - 1','def f(n: int, k: int) -> int:\n    if n < 1:\n        return k % 7\n    return max(f(n - 1, k), f(n - 1, k + 1))','O(2^n)','O(n)',[[9n,1n]],.1],
 ['steps of two, and halves that may not come','def steps_two(n: int) -> int:\n    var x = n\n    var t = 0\n    while x > 0:\n        if x % 4 == 3:\n            x = x / 2\n        else:\n            x -= 2\n        t += 1\n    return t','O(n)','O(1)',[[900n]],.3],
 ['work in every m-th trip, with steps of eight','def mth_two(n: int, m: int) -> int:\n    require m >= 1\n    var t = 0\n    var i = 0\n    while i < n:\n        if i % m == 0:\n            for j in range(m):\n                t += 1\n        i += 8\n    return t','O(m * n)','O(1)',[[4000n,8n]],.05],
 ['work in every m-th trip, where m moves','def m_moves(n: int, k: int) -> int:\n    require k >= 1\n    var m = k\n    var t = 0\n    for i in range(n):\n        if i % m == 0:\n            for j in range(m):\n                t += 1\n        m += 1\n    return t','O(k * n + n^2)','O(1)',[[60n,1n]],.01],
 ['two kinds of trips on one number','def kinds(n: int) -> int:\n    var x = n\n    var d = 2\n    while d * d <= x:\n        if x % d == 0:\n            x = x - 1\n        else:\n            d += 1\n    return d','O(n)','O(1)',[[900n]],.02],
 ['a long number that comes back','def restart(n: int, m: int, k: int) -> int:\n    var p = 1\n    for i in range(n):\n        p = p * 2\n    var x = 1\n    for i in range(m):\n        if i % 2 == 0:\n            x = p\n        else:\n            x = x * 2\n    var s = 0\n    for i in range(k):\n        s += x % 3\n    return s','O(k * m / log m + k * n / log n + m * n / log n + m^2 / log m + n^2 / log n)','O(m / log m + n / log n)',[[300n,40n,900n]],.1],
];
const least=(name,src,time,space,inputs,share)=>{
 const gap=src.includes('hi')?['hi - lo']:[];
 // Measure the written algorithm before algebraic rewrites can remove a loop.
 const fns=R.compile(src,{identities:false}),f=fns.at(-1),r=C.analyze(f,n=>fns.find(g=>g.name===n),R.decl,{gaps:new Set(gap)});
 ok(C.big(r.time)===time,name,'time',C.big(r.time),'expected',time);ok(C.big(r.space)===space,name,'space',C.big(r.space),'expected',space);
 let best=0;
 for(const args of inputs){
  const M={},out=V.execute(fns,args,{meter:M}),size=C.sizing(f,args),a=C.evaluate(r.time,size),b=C.evaluate(r.space,size);
  ok(out.ok&&M.steps<=a&&M.peak<=b,name,'goes past its limit',{args,steps:M.steps,a,peak:M.peak,b});best=Math.max(best,M.steps/a);
 }
 ok(best>=share,name,'comes no closer than',best);
};
for(const x of known){const t=Date.now();least(...x);if(process.env.T&&Date.now()-t>300)console.log(x[0],Date.now()-t)}
// No limit is right here, or none is found. Any formula would be wrong or a surprise.
for(const [name,src] of [['halving that starts again','def resets(n: int) -> int:\n    var c = n\n    var d = 1\n    while d * d <= n and c > 0:\n        if c % 2 == 0:\n            c = c / 2\n        else:\n            c = n * n\n            d += 1\n    return d'],['doubling nothing','mayhalt '+N+'    var x = 0\n    while x < n:\n        x = x * 2\n    return x'],['the other way','mayhalt '+N+'    var x = n\n    while x != 7:\n        x -= 1\n    return x'],['a square that is never met','mayhalt '+N+'    var i = 0\n    while i * i != n:\n        i += 1\n    return i'],['a limit that moves','mayhalt '+N+'    var x = 1\n    var y = n\n    while x < y:\n        x = x * 2\n        y = y * 2\n    return x']]){
 const fns=R.compile(src);let r=null;try{r=C.analyze(fns.at(-1),()=>null,R.decl)}catch(e){if(!(e instanceof C.Unknown))throw e}ok(!r,name,r&&C.show(r.time));
}
// ---- Claims: [name, header without the colon, body, null or the refusal, a part of the proof or message]
const grid='    var t = 0\n    for i in range(n):\n        for j in range(n):\n            t += i\n    return t',P=grid;
const claims=[
 ['exactly right','def f(n: int) -> int time O(n^2) space O(1)',P,null,'Time · At most 6 n^2 + 7 n + 5 steps for every input, so O(n^2).'],
 ['either order, a comma','def f(n: int) -> int space O(1), time O(n ** 2)',P,null,'Space · At most'],
 ['one of them','def f(n: int) -> int space O(1)',P,null,'Space ·'],
 ['more than needed','def f(n: int) -> int time O(n^3)',P,null,'Even O(n^2) is proved.'],
 ['a log more','def f(n: int) -> int time O(n^2 log n)',P,null,'Even O(n^2) is proved.'],
 ['an exponential covers it','def f(n: int) -> int time O(2^n)',P,null,'Even'],
 ['factors do not matter','def f(n: int) -> int time O(3 * n * (n - 1) / 2 + 5)',P,null,'Time'],
 ['a sum','def f(n: int) -> int time O(n + n^2)',P,null,'Time'],
 ['too little','def f(n: int) -> int time O(n)',P,'TimeBound','The proved limit is O(n^2)'],
 ['too little by a log','def f(n: int) -> int time O(n log n)',P,'TimeBound','The loop on line 3 runs at most n times. The loop on line 4 runs at most n times in each trip of the loop around it.'],
 ['a power just below','def f(n: int) -> int time O(n^1.99)',P,'TimeBound','O(n^2)'],
 ['logs of any power','def f(n: int) -> int time O(n log(n)^9)',P,'TimeBound','O(n^2)'],
 ['constant','def f(n: int) -> int time O(1)',P,'TimeBound','O(n^2)'],
 ['no such input','def f(n: int) -> int time O(m^2)',P,'Syntax','m is not an input of f. The inputs are n.'],
 ['open','def f(n: int) -> int time O(n^2',P,'Syntax','Close the parenthesis'],
 ['twice','def f(n: int) -> int time O(n^2) time O(n^2)',P,'Syntax','Claim the time once.'],
 ['something else','def f(n: int) -> int time O(n^2) fast',P,'Syntax','at the end of the header'],
 ['nothing inside','def f(n: int) -> int time O()',P,'Syntax','something is missing'],
 ['zero','def f(n: int) -> int time O(0)',P,'Syntax','O(1) for a constant'],
 ['an unclear log','def f(n: int) -> int time O(log n^2)',P,'Syntax','write log(n)^2 or log(n^2)'],
 ['the power of a log','def f(n: int) -> int time O(log(n)^2)','    var x = n\n    var t = 0\n    while x > 0:\n        var y = n\n        while y > 0:\n            y = y / 2\n            t += 1\n        x = x / 2\n    return t',null,'log(n)^2'],
 ['a log of a power','def f(n: int) -> int time O(log(n^2))','    var x = n\n    while x > 0:\n        x = x / 2\n    return x',null,'Time'],
 ['a root','def f(n: int) -> int time O(sqrt(n))','    var i = 0\n    while i * i <= n:\n        i += 1\n    return i',null,'sqrt(n)'],
 ['half a power','def f(n: int) -> int time O(n^0.5)','    var i = 0\n    while i * i <= n:\n        i += 1\n    return i',null,'sqrt(n)'],
 ['a root is not a log','def f(n: int) -> int time O(log n)','    var i = 0\n    while i * i <= n:\n        i += 1\n    return i','TimeBound','O(sqrt(n))'],
 ['the length of an array','def f(a: int[90]) -> int time O(len(a))','    var t = 0\n    for x in a:\n        t += x\n    return t',null,'len(a)'],
 ['an array without len','def f(a: int[90]) -> int time O(a)','    return len(a)','Syntax','write len(a) for its length'],
 ['the product of two','def f(n: int, m: int) -> int time O(n m)','    var t = 0\n    for i in range(n):\n        for j in range(m):\n            t += 1\n    return t',null,'m * n'],
 ['a sum does not cover a product','def f(n: int, m: int) -> int time O(n + m)','    var t = 0\n    for i in range(n):\n        for j in range(m):\n            t += 1\n    return t','TimeBound','O(m * n)'],
 ['squares cover a product','def f(n: int, m: int) -> int time O(n^2 + m^2)','    var t = 0\n    for i in range(n):\n        for j in range(m):\n            t += 1\n    return t',null,'Time'],
 ['a log of another input below the line','def f(n: int, m: int) -> int time O(n / log m)','    var t = 0\n    for i in range(n):\n        t += 1\n    return t','TimeBound','O(n)'],
 ['one of two inputs','def f(n: int, m: int) -> int time O(n)','    var t = 0\n    for i in range(n):\n        t += 1\n    for j in range(m):\n        t += 1\n    return t','TimeBound','O(m + n)'],
 ['a difference','def f(lo: int, hi: int) -> int time O(hi - lo)','    var t = 0\n    for i in range(lo, hi):\n        t += 1\n    return t',null,'hi - lo'],
 ['the wrong difference','def f(lo: int, hi: int) -> int time O(lo - hi)','    var t = 0\n    for i in range(lo, hi):\n        t += 1\n    return t','TimeBound','No proof'],
 ['a difference of one name','def f(lo: int, hi: int) -> int time O(hi - 2 * lo)','    return 1','Syntax','one input minus another'],
 ['large numbers take time','def f(n: int) -> int time O(n)','    var x = 1\n    for i in range(n):\n        x = x * 2\n    return x','TimeBound','O(n^2 / log n)'],
 ['large numbers take space','def f(n: int) -> int space O(1)','    var x = 1\n    for i in range(n):\n        x = x * 2\n    return x','SpaceBound','O(n / log n)'],
 ['an array of a fixed size','def f(n: int) -> int space O(1)','    var a: int[=50] = n\n    return a[3]',null,'At most 50 words'],
 ['calls take space','def f(n: int, k: int) -> int space O(1)','    if n < 1:\n        return k % 7\n    return max(f(n - 1, k), f(n - 1, k + 1))','SpaceBound','O(n)'],
 ['no limit','mayhalt def f(n: int) -> int time O(n^9)','    var x = n\n    while x > 1:\n        if x % 2 == 0:\n            x = x / 2\n        else:\n            x = 3 * x + 1\n    return x','TimeBound','No limit was found for the number of trips'],
 ['squares of squares','def f(n: int) -> int time O(2^n)','    var x = 3\n    for i in range(n):\n        x = x * x\n    return x','TimeBound','No limit was found for a number that grows'],
 ['never ends','nohalt def f(n: int) time O(1)','    while true:\n        print(n)','TimeBound','runs that never end'],
 ['the last call is a loop','def f(n: int, k: int) -> int time O(n) space O(1)','    if n < 1:\n        return k % 7\n    return f(n - 1, k + 1)',null,'Space'],
 ['ends for some','somehalt def f(n: int) -> int when n > 0 time O(1)','    while n < 1:\n        print(n)\n    return n','TimeBound','runs that never end'],
 ['halts','halt def f(n: int) -> int time O(n^2)',P,null,'Time'],
];
for(const [name,head,body,code,part] of claims){
 const t0=Date.now(),r=R.check(head+':\n'+body);if(process.env.T&&Date.now()-t0>300)console.log(name,Date.now()-t0);
 if(!code)ok(r.ok&&r.proofs.some(p=>p.includes(part)),name,r.ok?r.proofs.slice(-3):r);
 else ok(!r.ok&&r.code===code&&r.line===(/No limit/.test(part)?r.line:1)&&r.message.includes(part),name,r);
}
// A claim of a function in the middle is checked too, and errors keep their lines.
const two='# first\ndef g(k: int) -> int time O(k) space O(1):   # a note: here\n    var t = 0\n    for i in range(k):\n        t += 1\n    return t\n\ndef main(n: int[0..90]) -> int time O(n^2):\n    var s = 0\n    for i in range(n):\n        s += g(i)\n    return s';
let r=R.check(two);ok(r.ok&&r.proofs.some(p=>p.startsWith('g · Time'))&&r.proofs.some(p=>p.startsWith('main · Time')),'two claims',r);
r=R.check(two.replace('O(k)','O(log k)'));ok(!r.ok&&r.code==='TimeBound'&&r.line===2,'the claim of a helper',r);
r=R.check(two.replace('return s','return q'));ok(!r.ok&&r.line===12,'a later line',r);
// The other tools read through the claims, and the program keeps them.
ok(R.run(two,[9n]).value===36n,'run');ok(H.decide(two).verdict==='halts','halt');ok(F.decide(two).verdict==='safe','safe');
const s=S.find(two,{deep:true});ok(!s.error&&s.source.includes('time O(k) space O(1):   # a note: here')&&s.source.includes('time O(n^2):')&&R.check(s.source).ok,'smart',s.source);
ok(emit(two).ok&&emit(two.replace('O(k)','O(1)')).ok===false,'native code');
ok(C.split(two).claims.length===2&&C.restore(C.split(two).source,C.split(two).claims)===two,'taken out and put back');
ok(R.check('def main(time: int, space: int) -> int:\n    let O = time + space\n    return O').ok,'time, space and O are still names');
// ---- Growth of real runs
const report=C.study(two,{budget:300});ok(report.ok&&report.functions.length===2&&report.functions.every(f=>f.match==='reached'),'real runs',report.functions.map(f=>f.match));
ok(C.study(N+'    var t = 0\n    for i in range(n):\n        if i * i * i == 7 * n * n * n + 5:\n            t += 1\n            for j in range(n):\n                t += 1\n    return t',{budget:2000}).functions[0].match==='falling','a limit that ordinary runs stay below');
ok(C.report(report).includes('Real runs grow as fast as this limit.'),'the report');
// The example in the documentation.
const example=fs.readFileSync(path.join(__dirname,'../../examples/cost/classics.rap'),'utf8');r=R.check(example);
ok(r.ok&&!r.proofs.some(p=>p.includes('Even'))&&r.proofs.filter(p=>p.includes(' · Time · ')).length===8&&r.proofs.filter(p=>p.includes(' · Space · ')).length===8,'classics',r);
// The guide: its programs, and the message that it shows.
const guide=fs.readFileSync(path.join(__dirname,'../COST.md'),'utf8');
for(const [,mark,src] of guide.matchAll(/<!-- (accepted|refused) -->\n```raptor\n([\s\S]*?)```/g)){r=R.check(src);ok(r.ok===(mark==='accepted'),'the guide',src,r);if(!r.ok)ok(guide.replace(/\s+/g,' ').includes(r.message),'its message',r.message)}
// The answer of a call is a record. The analysis once broke down here.
ok(C.study('record P:\n    x: int\n    y: int\ndef g(n: int[0..12], p: P) -> P:\n    if n == 0:\n        return p\n    let q: P = g(n - 1, P(p.y, p.x + 1))\n    return P(q.x + 1, q.y)\ndef f(n: int[0..12]) -> int:\n    return g(n, P(1, 2)).y',{budget:200}).ok,'a call that returns a record');
// ---- Formulas
const n=C.size('n'),m=C.size('m'),one=C.con(1n);
ok(C.covers(C.product(n,n),C.sum(n,one)).length===0&&C.covers(n,C.product(n,n)).length===1&&C.covers(n,C.logarithm(n)).length===0&&C.covers(C.logarithm(n),n).length===1,'which terms cover which');
ok(C.covers(C.sum(C.product(n,n),C.product(m,m)),C.product(n,m)).length===0&&C.covers(C.sum(n,m),C.product(n,m)).length===1,'the middle of two terms');
for(const p of [1.5,1.585,2,3])for(const v of [1n,9n,500n])ok(C.evaluate(C.power(C.sum(n,m,one),p),()=>v)>=Math.pow(2*Number(v)+1,p)*(1-1e-9),'a power of a sum',p);
for(const v of [1n,2n,3n,7n,8n,1000n,1n<<70n]){const at=()=>v,e=x=>C.evaluate(x,at),digits=v.toString(2).length;ok(e(C.logarithm(n))===digits&&e(C.logarithm(C.product(n,n)))>=(v*v).toString(2).length&&e(C.logarithm(C.sum(n,C.con(9n))))>=(v+9n).toString(2).length&&e(C.power(C.sum(n,n),.5))>=Math.sqrt(2*Number(v))*(1-1e-9),'a formula at '+v)}
// ---- Numbers instead of formulas: every admitted input is run, and none may take more.
{
 const V=from('vm.js'),many=[
  [3,'def f(n: int[0..90]) -> int:\n    var c = 0\n    for i in range(n):\n        for j in range(i):\n            c += 1\n    return c'],
  [3,'def f(n: int[5..700]) -> int:\n    var x: int = n\n    var c: int = 0\n    while x > 0:\n        x = x / 3\n        c = c + x\n    return c'],
  [3,'def f(n: int[-40..60], m: int[-9..9]) -> int:\n    var c: int = 0\n    var i: int = m\n    while i < n:\n        i = i + 1\n        c = c + i\n    return c'],
  [3,'def f(n: int[0..60]) -> int:\n    var w: int[=61] = 0\n    w[0] = 1\n    for c in range(1, 9):\n        var v: int = c\n        while v <= n:\n            w[v] = (w[v] + w[v - c]) % 1000003\n            v = v + 1\n    return w[n]'],
  [4,'def g(a: int[0..50], b: int[0..50]) -> int:\n    var x: int = a\n    var y: int = b\n    while y != 0:\n        let t: int = x % y\n        x = y\n        y = t\n    return x\ndef f(n: int[0..50]) -> int:\n    var s: int = 0\n    var i: int = 0\n    while i <= n:\n        s = s + g(i, n)\n        i = i + 1\n    return s'],
  [9,'def f(n: int[0..40]) -> int:\n    if n == 0:\n        return 1\n    return n * f(n - 1)'],
  [2,'def f(n: int[-6..6]) -> int:\n    return n * n + 1'],
  [2,'def f(n: int[-30..-10]) -> int:\n    var x: int = n\n    while x < 0:\n        x = x + 1\n    return x'],
 ];
 for(const [loose,s] of many){
  const [p]=C.proved(s,'f'),fns=R.compile(s),f=fns.at(-1);let most=0,room=0;
  const go=(i,args)=>{if(i<f.params.length){const d=R.decl(f.params[i]);for(let v=d.lo;v<=d.hi;v++)go(i+1,[...args,v]);return}const M={};const out=V.execute(fns,args,{meter:M});ok(out.ok,'runs',s,args);most=Math.max(most,M.steps);room=Math.max(room,M.peak)};
  go(0,[]);ok(p.when==='always'&&p.time.limit>=most&&p.space.limit>=room,'a run takes more',s,p.time.limit,most,p.space.limit,room);
  ok(p.time.limit<=loose*most&&p.space.limit<=8*room+8,'far too high',s,p.time.limit,most,p.space.limit,room);
 }
 ok(C.proved('mayhalt def f(n: int) -> int:\n    var x: int = n\n    while x != 0:\n        x = x - 1\n    return x','f').map(p=>p.when+' '+p.time.most+' '+p.time.limit).join()==='n >= 0 4 n + 4 null','a group of inputs without a limit in numbers');
 // Every factor of a formula, for every value in the range.
 for(const m of [[1,0,0],[2,1,0],[1.5,-1,0],[1,-1,0],[-1,2,0],[0,1,0],[1,0,1],[-2,0,1],[8,0,-1],[0.5,0.5,0]])for(const name of ['n','log n'])for(const [lo,hi] of [[1n,1n],[3n,70n],[60n,68n],[1n,40n]]){
  const x=C.formula([[3n,C.mono([[name,m]])],[2n,C.mono([])]]),w=Number(C.worst(x,()=>[lo,hi]));let top=0;for(let v=lo;v<=hi;v++)top=Math.max(top,C.evaluate(x,()=>v));
  ok(w>=top*(1-1e-12)&&(m[0]*m[2]<0||w<=top*(1+1e-6)+2),'the largest value',name,m,lo,hi,w,top);
 }
 // A word is 8 bytes for inputs of up to 16 bits, and longer for longer ones. Without a range there are no bytes to give.
 for(const [range,want] of [['[0..65535]','2 words (16 bytes)'],['[0..65536]','2 words (17 bytes)'],['[-9..4611686018427387904]','2 words (63 bytes)'],['','2 words']]){
  const s='def f(n: int'+range+') -> int:\n    var x: int = n\n    while x > 0:\n        x = x - 1\n    return x',say=C.spoken(C.proved(s,'f')[0])[1];ok(say.endsWith('at most '+want),'bytes',range,say)}
 const page=H.decide(many[0][1]);page.proved=C.proved(many[0][1],'f');ok(/Proved for every admitted input\n  Time    \u0398\(n\^2\), at most [\d,]+ steps\n  Memory  \u0398\(1\), at most 5 words \(40 bytes\)/.test(H.report(page)),'the halting report',H.report(page));
}
console.log('PASS '+checks+' checks of time and space: '+known.length+' textbook algorithms, '+claims.length+' claims, real runs and formulas.');
