'use strict';
// node least.js [PART/PARTS] [--src DIR]. Limits from below, and what the compiler finds out when nothing is written.
const path=require('path'),fs=require('fs'),at=process.argv.indexOf('--src'),src=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),R=require(src+'/engine.js'),C=require(src+'/cost.js'),L=require(src+'/least.js'),V=require(src+'/vm.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.map(w=>typeof w==='string'?w:JSON.stringify(w,(k,v)=>typeof v==='bigint'?String(v):v)).join(' '))};
// ---- No program here says anything about time or space. Name, program, time, space, and the time by the length of the input.
const programs=[
 ['fib','def f(n: int) -> int:\n    if n < 2:\n        return n\n    return f(n - 1) + f(n - 2)','Θ(n^2 / log n)','Θ(n / log n)','Θ(2^(2 digits(n)) / digits(n))'],
 ['trib','def f(n: int, k: int) -> int:\n    if n < 3:\n        return n\n    return max(max(f(n - 1, k), f(n - 2, k + 1)), f(n - 3, k)) % 1000','Θ(1.84^n)','Θ(n)','Θ(1.84^(2^digits(n)))'],
 ['prime','def f(n: int) -> bool:\n    if n < 2:\n        return false\n    var i = 2\n    while i * i <= n:\n        if n % i == 0:\n            return false\n        i += 1\n    return true','Θ(sqrt(n))','Θ(1)','Θ(2^(digits(n) / 2))'],
 ['prime2','def f(n: int) -> bool:\n    if n < 2:\n        return false\n    if n % 2 == 0:\n        return n == 2\n    var i = 3\n    while i * i <= n:\n        if n % i == 0:\n            return false\n        i += 2\n    return true','Θ(sqrt(n))','Θ(1)','Θ(2^(digits(n) / 2))'],
 ['find','def f(xs: int[1000], t: int) -> int:\n    for i in range(len(xs)):\n        if xs[i] == t:\n            return i\n    return 0 - 1','Θ(len(xs))','Θ(1)','Θ(len(xs))'],
 ['pairs','def f(xs: int[1000]) -> bool:\n    for i in range(len(xs)):\n        for j in range(i):\n            if xs[i] == xs[j]:\n                return true\n    return false','Θ(len(xs)^2)','Θ(1)','Θ(len(xs)^2)'],
 ['sorted','def f(xs: int[1000]) -> bool:\n    for i in range(1, len(xs)):\n        if xs[i] < xs[i - 1]:\n            return false\n    return true','Θ(len(xs))','Θ(1)','Θ(len(xs))'],
 ['count','def f(xs: int[1000]) -> int:\n    var c = 0\n    for i in range(len(xs)):\n        if xs[i] == 0:\n            for j in range(len(xs)):\n                c += 1\n    return c','Θ(len(xs)^2)','Θ(1)','Θ(len(xs)^2)'],
 ['gcdrec','def f(a: int, b: int) -> int:\n    require a >= 0 and b >= 0\n    if b == 0:\n        return a\n    return f(b, a % b)','Θ(log b)','Θ(1)','Θ(digits(b))'],
 ['power','def f(b: int[0..9], e: int) -> int:\n    var r = 1\n    var x = b\n    var k = e\n    while k > 0:\n        if k % 2 == 1:\n            r = r * x % 1000007\n        x = x * x % 1000007\n        k = k / 2\n    return r','Θ(log e)','Θ(1)','Θ(digits(e))'],
 ['digits','def f(n: int) -> int:\n    var x = n\n    var c = 0\n    while x > 0:\n        x = x / 10\n        c += 1\n    return c','Θ(log n)','Θ(1)','Θ(digits(n))'],
 ['cube','def f(n: int) -> int:\n    var i = 0\n    while i * i * i < n:\n        i += 1\n    return i','Θ(n^(1/3))','Θ(1)','Θ(2^(digits(n) / 3))'],
 ['tri','def f(n: int) -> int:\n    var s = 0\n    var i = 0\n    while s < n:\n        i += 1\n        s += i\n    return i','Θ(sqrt(n))','Θ(1)','Θ(2^(digits(n) / 2))'],
 ['nested logs','def f(n: int) -> int:\n    var t = 0\n    for i in range(n):\n        var j = 1\n        while j < n:\n            j = j * 2\n            t += 1\n    return t','Θ(n log n)','Θ(1)','Θ(2^digits(n) * digits(n))'],
 ['nested logs i','def f(n: int) -> int:\n    var t = 0\n    for i in range(n):\n        var j = i\n        while j > 0:\n            j = j / 2\n            t += 1\n    return t','Θ(n log n)','Θ(1)','Θ(2^digits(n) * digits(n))'],
 ['three deep','def f(n: int) -> int:\n    var t = 0\n    for i in range(n):\n        for j in range(i):\n            for k in range(j, n):\n                t += 1\n    return t','Θ(n^3)','Θ(1)','Θ(2^(3 digits(n)))'],
 ['matrix','def f(n: int, m: int, k: int) -> int:\n    var t = 0\n    for i in range(n):\n        for j in range(m):\n            for l in range(k):\n                t += i * j\n    return t','Θ(k * m * n)','Θ(1)','Θ(2^digits(k) * 2^digits(m) * 2^digits(n))'],
 ['negative','def f(n: int) -> int:\n    var x = n\n    while x < 0:\n        x += 1\n    return x','Θ(n)','Θ(1)','Θ(2^digits(n))'],
 ['fibloop','def f(n: int) -> int:\n    var a = 0\n    var b = 1\n    for i in range(n):\n        let c = a + b\n        a = b\n        b = c\n    return a','Θ(n^2 / log n)','Θ(n / log n)','Θ(2^(2 digits(n)) / digits(n))'],
 ['harmonic2','def f(n: int) -> int:\n    var t = 0\n    for i in range(1, n):\n        for j in range(n / i):\n            t += 1\n    return t','Θ(n log n)','Θ(1)','Θ(2^digits(n) * digits(n))'],
 ['collatz','mayhalt def f(n: int) -> int:\n    var x = n\n    while x > 1:\n        if x % 2 == 0:\n            x = x / 2\n        else:\n            x = 3 * x + 1\n    return x','Ω(log n)','Ω(1)','Ω(digits(n))'],
 ['min','def f(n: int, m: int) -> int:\n    var t = 0\n    var i = 0\n    while i < n and i < m:\n        i += 1\n    return i','Θ(n)','Θ(1)','Θ(2^digits(n))'],
 ['swapgcd','def f(a: int, b: int) -> int:\n    var x = max(a, 0)\n    var y = max(b, 0)\n    while y != 0:\n        let t = y\n        y = x % y\n        x = t\n    return x','Θ(log b)','Θ(1)','Θ(digits(b))'],
 ['subgcd','def f(a: int, b: int) -> int:\n    require a > 0 and b > 0\n    var x = a\n    var y = b\n    while x != y:\n        if x > y:\n            x -= y\n        else:\n            y -= x\n    return x','Θ(a + b)','Θ(1)','Θ(2^digits(a) + 2^digits(b))'],
 ['sieve','def f(n: int) -> int:\n    var t = 0\n    for i in range(2, n):\n        var j = i * i\n        while j < n:\n            j += i\n            t += 1\n    return t','Θ(n log n)','Θ(1)','Θ(2^digits(n) * digits(n))'],
 ['bubble','def f(xs: int[=64]) -> int:\n    var a: int[=64] = 0\n    var s = 0\n    for i in range(64):\n        a[i] = xs[i]\n    for i in range(64):\n        for j in range(63):\n            if a[j] > a[j + 1]:\n                let t = a[j]\n                a[j] = a[j + 1]\n                a[j + 1] = t\n                s += 1\n    return s','Θ(1)','Θ(1)','Θ(1)'],
 ['longest rise','def f(xs: int[1000]) -> int:\n    var best = 0\n    var i = 0\n    while i < len(xs):\n        var j = i\n        while j + 1 < len(xs) and xs[j] < xs[j + 1]:\n            j += 1\n        best = max(best, j - i)\n        i += 1\n    return best','Θ(len(xs)^2)','Θ(1)','Θ(len(xs)^2)'],
 ['gcd !=','def f(a: int, b: int) -> int:\n    require a >= 0 and b >= 0\n    var x = a\n    var y = b\n    while y != 0:\n        let t = y\n        y = x % y\n        x = t\n    return x','Θ(log b)','Θ(1)','Θ(digits(b))'],
 ['insertion','def f(xs: int[1000]) -> int:\n    var moves = 0\n    for i in range(1, len(xs)):\n        var j = i\n        while j > 0 and xs[j - 1] > xs[i]:\n            j -= 1\n            moves += 1\n    return moves','Θ(len(xs)^2)','Θ(1)','Θ(len(xs)^2)'],
 ['two sums','def f(xs: int[1000], t: int) -> bool:\n    var i = 0\n    var j = len(xs) - 1\n    while i < j:\n        if xs[i] + xs[j] == t:\n            return true\n        if xs[i] + xs[j] < t:\n            i += 1\n        else:\n            j -= 1\n    return false','Θ(len(xs))','Θ(1)','Θ(len(xs))'],
 ['binsearch','def f(xs: int[1000], t: int) -> int:\n    var lo = 0\n    var hi = len(xs)\n    while lo < hi:\n        let mid = (lo + hi) / 2\n        if xs[mid] < t:\n            lo = mid + 1\n        else:\n            hi = mid\n    return lo','Θ(log len(xs))','Θ(1)','Θ(log len(xs))'],
 ['divisors','def f(n: int) -> int:\n    var c = 0\n    for i in range(1, n + 1):\n        if n % i == 0:\n            c += 1\n    return c','Θ(n)','Θ(1)','Θ(2^digits(n))'],
 ['hanoi','def f(n: int) -> int:\n    if n <= 0:\n        return 0\n    return f(n - 1) + 1 + f(n - 1)','Θ(n^2 / log n)','Θ(n / log n)','Θ(2^(2 digits(n)) / digits(n))'],
 ['ackerlike','def f(n: int) -> int:\n    var t = 0\n    var i = 1\n    while i < n:\n        i = i * i + 1\n        t += 1\n    return t','Θ(log log n)','Θ(1)','Θ(log digits(n))'],
 ['text','def f(s: text[200]) -> bool:\n    var i = 0\n    var j = len(s) - 1\n    while i < j:\n        if s[i] != s[j]:\n            return false\n        i += 1\n        j -= 1\n    return true','Θ(len(s))','Θ(1)','Θ(len(s))'],
 ['product','def f(xs: int[1000]) -> int:\n    var p = 1\n    for x in xs:\n        p = p * x\n    return p','Θ(len(xs)^2)','Θ(len(xs))','Θ(len(xs)^2)'],
 ['one way or the other','def f(xs: int[=3], n: int, m: int) -> int:\n    var t = 0\n    if xs[1] > 5:\n        for i in range(n):\n            t += i * i + i\n        for i in range(m):\n            t += 1\n    else:\n        for i in range(n):\n            t += 1\n        for i in range(m):\n            t += i * i + i\n    return t','Θ(m + n)','Θ(1)','Θ(2^digits(m) + 2^digits(n))'],
 ['doubling from a thousand','def f(n: int) -> int:\n    var x = 1000\n    var t = 0\n    while x < n:\n        x = x * 2\n        t += 1\n    return t','Θ(log n)','Θ(1)','Θ(digits(n))'],
 ['two halves','def f(n: int, k: int) -> int:\n    if n < 2:\n        return k % 7\n    return max(f(n / 2, k), f(n / 2, k + 1))','Θ(n)','Θ(log n)','Θ(2^digits(n))'],
 ['merge','def f(n: int, k: int) -> int:\n    if n < 2:\n        return k % 7\n    var t = 0\n    for i in range(n):\n        t += i % 3\n    return max(f(n / 2, k), f(n / 2, k + 1)) + t % 5','Θ(n log n)','Θ(log n)','Θ(2^digits(n) * digits(n))'],
 ['subtract','def f(a: int, b: int) -> int:\n    require a >= 1\n    require b >= 1\n    var x = a\n    var y = b\n    while x != y:\n        if x > y:\n            x = x - y\n        else:\n            y = y - x\n    return x','Θ(a + b)','Θ(1)','Θ(2^digits(a) + 2^digits(b))'],
 ['steps of another size','def f(n: int, d: int) -> int:\n    require d >= 1\n    var i = 0\n    var t = 0\n    while i < n:\n        i += d\n        t += 1\n    return t','Θ(n)','Θ(1)','Θ(2^digits(n))'],
 ['a share and a hundred','def f(n: int) -> int:\n    var t = 0\n    for i in range(1, n):\n        var j = 0\n        let m = n / i + 100\n        while j < m:\n            t += 1\n            j += 1\n    return t','Θ(n log n)','Θ(1)','Θ(2^digits(n) * digits(n))'],
 ['three loops and a test','def triples(n: int) -> int:\n    var c = 0\n    for a in range(1, n):\n        for b in range(a, n):\n            for d in range(b, n):\n                if a * a + b * b == d * d:\n                    c += 1\n    return c','Θ(n^3)','Θ(1)','Θ(2^(3 digits(n)))'],
 ['factors','def factor_count(n: int) -> int:\n    var x = n\n    var d = 2\n    var c = 0\n    while d * d <= x:\n        if x % d == 0:\n            x = x / d\n            c += 1\n        else:\n            d += 1\n    return c','Θ(sqrt(n))','Θ(1)','Θ(2^(digits(n) / 2))'],
 ['gaps that halve','def shell(n: int) -> int:\n    var gap = n / 2\n    var c = 0\n    while gap > 0:\n        for i in range(gap, n):\n            c += 1\n        gap = gap / 2\n    return c','Θ(n log n)','Θ(1)','Θ(2^digits(n) * digits(n))'],
 ['division by an input','def base_loop(n: int, b: int) -> int:\n    require b >= 2\n    var x = n\n    var c = 0\n    while x > 0:\n        x = x / b\n        c += 1\n    return c','Θ(log n)','Θ(1)','Θ(digits(n))'],
 ['work in every m-th trip','def mod_loop(n: int, m: int) -> int:\n    require m >= 1\n    var c = 0\n    for i in range(n):\n        if i % m == 0:\n            for j in range(m):\n                c += 1\n    return c','Θ(m + n)','Θ(1)','Θ(2^digits(m) + 2^digits(n))'],
 ['growth by three','def tripling(n: int) -> int:\n    var i = 1\n    var c = 0\n    while i < n:\n        for j in range(i):\n            c += 1\n        i = i * 3\n    return c','Θ(n)','Θ(1)','Θ(2^digits(n))'],
 ['digits that differ','def gray(n: int) -> int:\n    var c = 0\n    var i = 1\n    while i <= n:\n        var j = n\n        while j > i:\n            j = j / 2\n            c += 1\n        i = i * 2\n    return c','Θ(log(n)^2)','Θ(1)','Θ(digits(n)^2)'],
 ['merge without the rest','def prefix_pairs(xs: int[1000], ys: int[1000]) -> int:\n    var i = 0\n    var j = 0\n    var c = 0\n    while i < len(xs) and j < len(ys):\n        if xs[i] < ys[j]:\n            i += 1\n        else:\n            j += 1\n            c += 1\n    return c','Θ(len(xs) + len(ys))','Θ(1)','Θ(len(xs) + len(ys))'],
 ['search for a text','def substring(s: text[1000], p: text[1000]) -> int:\n    var i = 0\n    while i + len(p) <= len(s):\n        var j = 0\n        while j < len(p) and i + j < len(s) and s[i + j] == p[j]:\n            j += 1\n        if j == len(p):\n            return i\n        i += 1\n    return 0 - 1','Θ(len(p) * len(s))','Θ(1)','Θ(len(p) * len(s))'],
 ['a number from text','def parse(s: text[1000]) -> int:\n    var v = 0\n    for c in s:\n        v = v * 10 + c % 10\n    return v','Θ(len(s)^2 / log len(s))','Θ(len(s) / log len(s))','Θ(len(s)^2 / log len(s))'],
 ['odd trips add one','def half3(n: int) -> int:\n    var x = n\n    var t = 0\n    while x > 1:\n        if x % 2 == 0:\n            x = x / 2\n        else:\n            x += 1\n        t += 1\n    return t','Θ(log n)','Θ(1)','Θ(digits(n))'],
 ['halving in every k-th trip','def half1(n: int) -> int:\n    var x = n\n    var t = 0\n    while x > 0:\n        if x % 1000 == 999:\n            x = x / 2\n        else:\n            x -= 1\n        t += 1\n    return t','Θ(log n)','Θ(1)','Θ(digits(n))'],
 ['two pointers','def f(n: int) -> int:\n    var a = 0\n    var b = n\n    var t = 0\n    while a < b:\n        while a < b and a % 3 != 0:\n            a += 1\n        a += 1\n        b -= 1\n        t += 1\n    return t','Θ(n)','Θ(1)','Θ(2^digits(n))'],
 ['a loop inside that may not run','def f(n: int, m: int) -> int:\n    var s = 1\n    var y = 0\n    for i in range(n):\n        s += s\n        while y < i and s < m:\n            s += 1\n            y += 1\n    return s','Θ(n^2 / log n)','Θ(n / log n)','Θ(2^(2 digits(n)) / digits(n))'],
 ['calls on the other side','def f(n: int, k: int) -> int:\n    if n < 1:\n        return k % 7\n    if k % 2 == 0:\n        return 3\n    else:\n        return max(f(n - 1, k), f(n - 1, k + 2))','Θ(2^n)','Θ(n)','O(2^(2^digits(n)))'],
 ['a tree with any split','def f(lo: int, hi: int) -> int:\n    if hi - lo < 2:\n        return lo % 97\n    let p = lo + 1 + lo * lo % (hi - lo - 1)\n    return max(f(lo, p), f(p, hi))','Θ(hi - lo)','Θ(hi - lo)','Θ(2^digits(hi - lo))'],
 ['any split','def f(lo: int, hi: int) -> int:\n    if hi - lo < 2:\n        return 0\n    let p = lo + lo * lo % (hi - lo)\n    var t = 0\n    for i in range(lo, hi):\n        t += 1\n    return max(f(lo, p), f(p + 1, hi)) + t','Θ((hi - lo)^2)','Θ(hi - lo)','Θ(2^(2 digits(hi - lo)))'],
 ['halves down to another input','def down_to(n: int, m: int) -> int:\n    require m >= 1\n    var j = n\n    var c = 0\n    while j > m:\n        j = j / 2\n        c += 1\n    return c','Θ(log n)','Θ(1)','Θ(digits(n))'],
 ['halves down to a number that doubles','def both(n: int, m: int) -> int:\n    require m >= 1\n    var c = 0\n    var i = m\n    while i < n:\n        var j = n\n        while j > i:\n            j = j / 2\n            c += 1\n        i = i * 2\n    return c','Θ(log(n)^2)','Θ(1)','Θ(digits(n)^2)'],
 ['digits of shares','def shares(n: int, m: int) -> int:\n    require m >= 1 and n >= 0\n    var c = 0\n    var i = 1\n    while i <= n:\n        var x = n / i\n        while x > 0:\n            x = x / 2\n            c += 1\n        i = i * 2\n    return c','Θ(log(n)^2)','Θ(1)','Θ(digits(n)^2)'],
 ['halves of a share','def share(n: int, m: int) -> int:\n    require m >= 1 and n >= 0\n    var x = n / m\n    var c = 0\n    while x > 0:\n        x = x / 2\n        c += 1\n    return c','Θ(log n)','Θ(1)','Θ(digits(n))'],
];
const say=b=>b.big?b.exact?b.big:b.big+' '+b.grows:b.grows;
const which=process.argv.slice(2).find(x=>/^\d+\/\d+$/.test(x)),part=which?which.split('/').map(Number):[0,1];
for(const [i,[name,s,time,space,length]] of programs.entries()){
 if(i%part[1]!==part[0])continue;
 const f=C.study(s,{runs:false}).functions.at(-1);
 ok(say(f.both.time)===time&&say(f.both.space)===space&&f.both.time.length===length,name,[say(f.both.time),say(f.both.space),f.both.time.length],'expected',[time,space,length]);
 // Real runs of each family that is named take at least that much.
 const fns=R.compile(s),g=fns.at(-1),find=n=>fns.find(x=>x.name===n);let up=null,runs=0;try{up=C.limits(g,find,R.decl)}catch(e){if(!(e instanceof C.Unknown))throw e}
 const r=L.search(g,find,R.decl,(k,x)=>!up?['']:C.constant(up[k])!==null?[]:C.covers(L.formula(x),up[k]).map(t=>C.show(new Map([['',t]]))));
 for(const k of ['time','space'])for(const q of new Set([r.every,...r.parts[k]]))if(q)for(const args of L.samples(g,R.decl,q,400)){
  const M={};let cut=false;const o=V.execute(fns,args,{meter:M,trip:()=>(cut=M.steps>200000)});if(cut||!o.ok)continue;runs++;
  const v=L.value(q[k],C.sizing(g,args)),got=k==='time'?M.steps:M.peak;ok(v<=got*(1+1e-9),name,k,'takes',got,'where at least',v,'was proved for',args.map(String));
  if(up)ok(got<=C.evaluate(up[k],C.sizing(g,args)),name,k,'takes',got,'where at most',C.show(up[k]),'was proved for',args.map(String));
 }
 // The two limits never cross.
 if(up)for(const k of ['time','space'])for(const q of r.parts[k])for(const at of [...L.samples(g,R.decl,q,128).map(args=>C.sizing(g,args)),...q.family.gap||q.made?[]:[1n<<20n,1n<<60n,1n<<300n].map(v=>()=>v)]){const v=L.value(q[k],at),w=C.evaluate(up[k],at);ok(v<=w,name,k,'at least',v,'and at most',w)}
 ok(runs>1||/\^[n3]| \* /.test(time),name,'has runs');
}
if(part[0]===0){
 // ---- Traps: what looks like work and is not. The limit from below has to stay low.
 const traps=[
  ['a loop that is left early','def f(n: int) -> int:\n    for i in range(n):\n        if i == 5:\n            return i\n    return 0','1'],
  ['a second test','def f(n: int, m: int) -> int:\n    var i = 0\n    while i < n and i < 9:\n        i += 1\n    return i','1'],
  ['a counter that jumps','def f(n: int) -> int:\n    var i = 0\n    while i < n:\n        i += n\n    return i','1'],
  ['a jump once','def f(n: int) -> int:\n    var i = 0\n    while i < n:\n        if i == 3:\n            i = n\n        i += 1\n    return i','1'],
  ['a limit that shrinks','def f(n: int) -> int:\n    var i = 0\n    var m = n\n    while i < m:\n        m = m / 2\n        i += 1\n    return i','log'],
  ['steps that double','def f(n: int) -> int:\n    var i = 0\n    var d = 1\n    while i < n:\n        i += d\n        d += d\n    return i','log'],
  ['a small number that repeats','def f(n: int) -> int:\n    var x = 1\n    for i in range(n):\n        x = x * 2 % 7\n    return x','n'],
  ['calls that stop at once','def f(n: int, k: int) -> int:\n    if n < 1 or k > 5:\n        return 1\n    return f(n - 1, k + 1) + f(n - 1, k + 2)','1'],
  ['a chain that is left early','def f(a: int, b: int) -> int:\n    var x = a\n    var y = b\n    while y > 0 and x < 100:\n        let r = x % y\n        x = y\n        y = r\n    return x','1'],
  ['a branch that no input takes','def f(n: int) -> int:\n    var t = 0\n    if n % 2 == 0:\n        if n % 4 == 1:\n            for i in range(n):\n                t += 1\n    return t','1'],
  ['calls that stop early','def f(n: int) -> int:\n    if n < 100000 or n > 0:\n        return 1\n    return f(n - 1)','1'],
 ];
 for(const [name,s,want] of traps){
  const fns=R.compile(s),g=fns.at(-1),r=L.search(g,n=>fns.find(x=>x.name===n),R.decl),t=r?L.show(r.time.time):'1';
  ok(want==='1'?!/[a-z]/.test(t):want==='log'?!/\bn\b(?<!log n)/.test(t):/^n/.test(t),'trap:',name,t);
 }
 {  // The pattern may be longer than the text. Then there is no trip.
  const fns=R.compile('def f(a: text[400], b: text[400]) -> int:\n    var i = 0\n    while i + len(b) <= len(a):\n        var j = 0\n        while j < len(b) and i + j < len(a) and b[j] <= 1:\n            j += 1\n        if j >= len(b):\n            return i\n        i += 1\n    return i'),r=L.attempt(fns.at(-1),()=>null,R.decl,{like:'zeros'});ok(!r||!/[a-z]/.test(L.show(r.time)),'a search without a trip',r&&L.show(r.time));
 }
 {  // This loop reads the pattern to its end. So the work after it is not done.
  const fns=R.compile('def f(a: int[400], b: int[400]) -> int:\n    var j = 0\n    var c = 0\n    while j < len(b) and j < len(a):\n        if a[j] == b[j]:\n            c += 1\n        j += 1\n    if j < len(b):\n        for i in range(len(b)):\n            for k in range(len(b)):\n                c += 1\n    return c'),r=L.attempt(fns.at(-1),()=>null,R.decl,{like:'last'});ok(r&&L.show(r.time)==='len(b) + 1','a pattern that is read to its end',r&&L.show(r.time));
 }
 {  // Inputs built backwards have to pass every test on the way.
  const fns=R.compile('def f(a: int, b: int) -> int:\n    var x = a\n    var y = b\n    while y > 0 and x < 100:\n        let r = x % y\n        x = y\n        y = r\n    return x'),r=L.attempt(fns.at(-1),()=>null,R.decl,{chain:true});ok(!r||!/[a-z]/.test(L.show(r.time)),'a chain that is left early, built backwards',r&&L.show(r.time));
 }
 {  // s ends at n - n * (2n - 1), where one part of the formula rises and the other falls.
  const fns=R.compile('def f(n: int, m: int) -> int:\n    var s = n\n    for i in range(n):\n        for j in range(1, 2 * n):\n            s -= 1\n    for i in range(s, n):\n        s += 0\n    return s'),f=fns.at(-1),r=L.attempt(f,()=>null,R.decl,{gap:['m','n']});
  for(const args of [[1n,65n],[2n,66n],[9n,99n]]){const M={};V.execute(fns,args,{meter:M});const v=r&&L.value(r.time,C.sizing(f,args));ok(r&&v<=M.steps,'a number that rises and falls',args,M.steps,v)}
 }
 // ---- For which inputs does it end?
 const ex=n=>fs.readFileSync(path.join(__dirname,'../../examples/halting/'+n+'.rap'),'utf8'),ends=n=>C.growth(ex(n)).at(-1);
 let g=ends('countdown');ok(g.ends.length===1&&g.ends[0].when==='n >= 0'&&g.ends[0].time==='\u0398(n)'&&g.never[0]==='n <= -1','countdown',g);
 g=ends('gcd');ok(g.ends.some(e=>e.when==='a >= 1 and b >= 1'&&e.time==='\u0398(a + b)')&&g.never.length===3,'gcd',g);
 g=ends('drift');ok(g.ends.length===2&&g.ends[1].time==='\u0398(n)','drift',g);
 g=ends('stream');ok(!g.ends.length&&g.never[0]==='always','stream',g);
 g=ends('collatz');ok(g.open[0]==='n >= 3'&&g.ends[0].when==='n <= 2','collatz',g);
 ok(C.report(C.study(ex('drift'),{runs:false})).includes('never ends when n >= 1 and step >= 0'),'the report names the inputs');
 // ---- The report. Factors of a limit from below are rounded down.
 for(const [q,want] of [[[10001n,10n],'1000 n'],[[2n,3n],'0.666 n'],[[7n,1n],'7 n'],[[1999n,1000n],'1.99 n']]){const t=C.atleast(L.scale(L.atom('n'),q));ok(t===want,'factor',t,want)}
 const two='def f(n: int) -> int:\n    var t = 0\n    for i in range(n):\n        t += 1\n    return t';
 // The unpriced counter folds away. A space claim preserves the loop so its
 // inferred time bound, coefficients and measured report remain testable.
 const folded=C.study(two,{runs:false}).functions[0];
 ok(say(folded.both.time)==='Θ(1)','folded counter',folded.both.time);
 const text=C.report(C.study(two.replace('-> int:', '-> int space O(1):'),{budget:200}));
 ok(/time    \u0398\(n\)\n/.test(text)&&/at least 5 n \+ 5 steps when n >= 64/.test(text)&&/length  time \u0398\(2\^digits\(n\)\)/.test(text)&&/steps, proved \d+ to \d+/.test(text),'report',text);
 ok(R.check('def f(n: int) -> int time O(n^2 / log n) space O(n / log n):\n    var x = 1\n    for i in range(n):\n        x *= 2\n    return x').ok,'a claim with a log below the line');
 ok(R.check('def f(n: int) -> int time O(n^(1/3)):\n    var i = 0\n    while i * i * i <= n:\n        i += 1\n    return i').ok,'a claim with a third');
 for(const bad of ['n / n','n / (n + 1)','n / log','n^(1/0)','1 / log log n'])ok(R.check('def f(n: int) -> int time O('+bad+'):\n    return n').ok===false,'refused:',bad);
 // Growth never stands in the way of a program.
 const E=at>=0?null:require('node:child_process').execFileSync(path.join(src,'raptor'),['check',path.join(__dirname,'../../examples/cost/classics.rap')]).toString();
 if(E){const j=JSON.parse(E);ok(j.growth.length===9&&j.growth.every(x=>x.time[0]==='\u0398'&&x.space[0]==='\u0398'),'check shows the growth of every function',j.growth)}
}
console.log('PASS '+checks+' checks of limits from below: '+programs.length+' programs without a claim'+(which?', part '+which:'')+'.');
