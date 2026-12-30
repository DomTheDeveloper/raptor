// Functions that change the arrays they are given, and arrays that come from outside, in the
// checker, the interpreter and the native program.
const fs=require('fs'),os=require('os'),path=require('path'),cp=require('child_process'),at=process.argv.indexOf('--src');
const SRC=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),from=n=>require(path.join(SRC,n));
const R=from('errors.js'),V=from('vm.js'),E=from('engine.js'),emit=from('emit.js'),C=from('cost.js'),{decide}=from('halt.js'),{tight}=from('tight.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
const jobs=[];let shared=0;   // the jobs from here on also run with the ordinary memory of a native program
const yes=(name,src,...runs)=>{
 const c=R.check(src);ok(c.ok,name,'is accepted',c.code,c.line,c.message);
 for(const [args,want] of runs){const given=args.map(x=>typeof x==='string'?[...x].map(c=>BigInt(c.charCodeAt())):Array.isArray(x)?x.map(BigInt):BigInt(x)),kept=JSON.stringify(given.map(String)),r=V.execute(E.compile(src),given);ok(r.ok&&String(r.value)===String(want),name,args,'gives',r.ok?r.value:r.code,'and not',want);ok(JSON.stringify(given.map(String))===kept,name,'leaves its input alone')}
 const e=emit(src,'raptor_t'+jobs.length);ok(e.ok,name,e.message);jobs.push({name,e,runs});return e;
};
const no=(name,src,code,line)=>{const c=R.check(src);ok(!c.ok&&c.code===code&&(!line||c.line===line),name,'is refused with',code,line||'','and not',c.ok?'accepted':c.code+' '+c.line+' '+c.message)};

// A plain def requires a proof. Check its diagnostic as well as the
// explicit mayhalt program, its actual fuel check and all original outputs.
function limited(line,name,src,...runs){
 no(name+' needs a proof',src.replace(/^mayhalt def /gm,'def '),'UnboundedError',line);
 ok(R.run(src,runs[0][0],{fuel:0}).code==='FuelExhaustedError',name,'counts steps');
 ok(yes(name,src,...runs).service,name,'native code counts steps');
}

// ---- A text of a fixed length, and one of any length, next to an array.
yes('a text of a fixed length','def main(a: text[=3], b: text[9], xs: int[4], n: int) -> int:\n    var t = a[0] * 100 + len(b)\n    for i in range(3):\n        t = t * 7 + a[i]\n    for c in b:\n        t = t * 3 + c\n    return t * n + sum(xs)\n',[['abc','de',[1,2],3],90000954]);

// ---- What a helper does to an array stays done.
const swap='def swap(a: int[100], i: int[0..99], j: int[0..99]):\n    if i < len(a) and j < len(a):\n        let t = a[i]\n        a[i] = a[j]\n        a[j] = t\n';
yes('swap',swap+'def main(xs: int[100]) -> int:\n    swap(xs, 0, 2)\n    swap(xs, 0, 1)\n    var t = 0\n    for x in xs:\n        t = t * 10 + x\n    return t\n',[[[1,2,3]],231],[[[]],0],[[[5]],5]);
const quick='halt def sort(a: int[1000], lo: int, hi: int):\n    require lo >= 0\n    if lo < hi and hi < len(a):\n        let pivot = a[hi]\n        var i: int[0..1000] = lo\n        for j in range(lo, hi):\n            if a[j] < pivot:\n                a[i], a[j] = a[j], a[i]\n                i += 1\n        a[hi] = a[i]\n        a[i] = pivot\n        sort(a, lo, i - 1)\n        sort(a, i + 1, hi)\n';
const e1=yes('quicksort',quick+'halt def main(xs: int[1000]) -> int:\n    sort(xs, 0, len(xs) - 1)\n    var t = 0\n    for x in xs:\n        t = t * 10 + x\n    return t\n',[[[3,1,4,1,5,9,2,6]],11234569],[[[]],0],[[[2,-1]],-8]);
ok(e1.fast,'an array from outside runs on machine words');
yes('tail call','def rev(a: int[50], i: int[0..50]):\n    let j = len(a) - 1 - i\n    if i < j:\n        a[i], a[j] = a[j], a[i]\n        rev(a, i + 1)\ndef main(xs: int[50]) -> int:\n    rev(xs, 0)\n    var t = 0\n    for x in xs:\n        t = t * 10 + x\n    return t\n',[[[1,2,3,4,5]],54321],[[[]],0],[[[1,2]],21]);
yes('returned tail call','def go(a: int[=3], b: int[=3], d: int[0..9]) -> int:\n    a[d % 3] += d\n    if d == 0:\n        return a[0] * 100 + b[0]\n    return go(b, a, d - 1)\ndef main(n: int[0..9]) -> int:\n    var x: int[=3] = 0\n    var y: int[=3] = 1\n    let r = go(x, y, n)\n    return r * 1000000 + sum(x) * 1000 + sum(y)\n',[[4],4006007],[[0],1000003]);
yes('a result and a change','def inc(a: int[=5]) -> int:\n    a[0] += 1\n    return a[0]\ndef main(n: int) -> int:\n    var a: int[=5] = 0\n    var t = 0\n    if n > 3 and inc(a) > 0 or inc(a) == 1:\n        t = 100\n    let u = inc(a) + inc(a) * 10\n    return t + u * 1000 + a[0]\n',[[5],32103],[[2],32103]);
yes('in a test','def inc(a: int[=5]) -> int:\n    a[0] += 1\n    return a[0]\ndef main(n: int) -> int:\n    var a: int[=5] = 0\n    var t = 0\n    while t < 100 and inc(a) < n:\n        t += 1\n    a[1] = inc(a)\n    a[abs(inc(a)) % 5] = 77\n    return t * 1000 + a[1] * 100 + a[2]\n',[[5],4677]);
limited(9,'while once(xs)','def once(a: int[50]) -> bool:\n    var swapped = false\n    for i in range(1, len(a)):\n        if a[i - 1] > a[i]:\n            a[i - 1], a[i] = a[i], a[i - 1]\n            swapped = true\n    return swapped\nmayhalt def main(xs: int[50]) -> int:\n    while once(xs):\n        pass\n    var t = 0\n    for x in xs:\n        t = t * 10 + x\n    return t\n',[[[3,1,2,9,4]],12349]);
yes('read before the change','def inc(a: int[=2]) -> int:\n    a[0] += 1\n    return 10\ndef main(n: int) -> int:\n    var a: int[=2] = n\n    return a[0] * 1000 + inc(a) + a[0]\n',[[3],3014]);
yes('through two functions','def set(a: int[5], v: int):\n    for i in range(len(a)):\n        a[i] = v\ndef more(a: int[5], v: int):\n    set(a, v + 1)\ndef main(xs: int[5]) -> int:\n    if len(xs) > 0 and xs[0] == 5:\n        more(xs, 1)\n        if xs[0] == 5:\n            return 1\n        return xs[0] + 100\n    return 0\n',[[[5]],102],[[[4]],0]);
yes('rows and columns','def f(a: int[=3][=4], n: int):\n    a[1][2] = n\n    a[0][0] += 5\ndef main(n: int) -> int:\n    var a: int[=3][=4] = 2\n    f(a, n)\n    return a[0][0] * 100 + a[1][2] * 10 + a[2][3]\n',[[6],762]);
yes('records','record P:\n    x: int\n    y: int[0..255]\ndef f(a: P[=3], n: int):\n    a[1].x = n\n    a[0] = P(4, 5)\ndef main(n: int) -> int:\n    var a: P[=3] = P(1, 2)\n    f(a, n)\n    return a[0].x * 1000 + a[0].y * 100 + a[1].x * 10 + a[1].y\n',[[7],4572]);
yes('the whole array','def f(a: int[=3], n: int):\n    a = [n, n + 1, a[0]]\ndef main(n: int) -> int:\n    var a: int[=3] = 2\n    f(a, n)\n    return a[0] * 100 + a[1] * 10 + a[2]\n',[[5],562]);
yes('small elements','def bump(a: u8[=4], i: int[0..3]):\n    a[i] = wrap(a[i] + 200)\ndef main(n: int[0..255]) -> int:\n    var a: u8[=4] = 100\n    bump(a, 1)\n    bump(a, 1)\n    return a[1] * 1000 + a[0]\n'.replace('wrap(a[i] + 200)','(a[i] + 200) % 256'),[[0],244100]);
// Too large for machine words after some elements are written: the exact version starts from the input again.
yes('a second attempt','def grow(a: int[10]):\n    for i in range(len(a)):\n        a[i] = a[i] * a[i]\ndef main(xs: int[10]) -> int:\n    grow(xs)\n    grow(xs)\n    return sum(xs)\n',[[[1,2,3]],98],[[[3,2147483647,5]],(2147483647n**4n+81n+625n)],[[[3,-(2n**62n)]],2n**248n+81n]);
yes('a loop over an array that changes','def f(a: int[5]):\n    if len(a) > 1:\n        a[1] = 100\ndef main(xs: int[5]) -> int:\n    var t = 0\n    for x in xs:\n        t += x\n        f(xs)\n    return t\n',[[[1,2,3]],104]);
yes('main changes its input','def main(xs: int[5], n: int) -> int:\n    for i in range(len(xs)):\n        xs[i] = xs[i] * xs[i] + n\n    return sum(xs)\n',[[[1,2,3],4],26],[[[],1],0]);
yes('two arrays','def add(a: int[8], b: int[8]):\n    for i in range(min(len(a), len(b))):\n        a[i] += b[i]\ndef main(a: int[8], b: int[8]) -> int:\n    add(a, b)\n    add(b, a)\n    return sum(a) * 1000 + sum(b)\n',[[[1,2,3],[4,5]],15021]);
yes('a sort keeps the range',quick.replace(/^halt /,'').replace('a: int[1000]','a: int[1000]')+'def main(n: int[0..50]) -> int:\n    var a: int[=100] = 0\n    for i in range(100):\n        a[i] = (i * 37 + n) % 100\n    sort(a, 0, 99)\n    var b: int[=100] = 1\n    return b[a[n]] + a[n]\n',[[50],51]);

// ---- A list on its way into a function: its elements, as many as it has at that moment.
no('a longer result','def big(n: int[0..100]) -> int[100]:\n    list out: int[100] = []\n    for i in range(n):\n        append(out, i)\n    return out\ndef small(n: int[0..100]) -> int[10]:\n    return big(n)\ndef main(n: int[0..100]) -> int:\n    return len(small(n))\n','OutOfBoundsError',7);
no('a result of a wider type','def f(n: int) -> int[=60]:\n    var a: int[=60] = n\n    return a\ndef main(n: int) -> int:\n    var a: u8[=60] = f(n)\n    return a[0]\n','RangeError',5);
no('a list that is not full','def last(a: int[10]) -> int:\n    require len(a) == 10\n    return a[9]\ndef main(n: int) -> int:\n    list xs: int[10] = [n]\n    return last(xs)\n','RangeError',6);
no('a list changes while a loop goes through it','def set(a: int[10]):\n    if len(a) > 0:\n        a[0] = 7\ndef main(n: int) -> int:\n    list xs: int[10] = [n, 2]\n    var t = 0\n    for x in xs:\n        set(xs)\n        t += x\n    return t\n','ImmutableError',8);
// A list holds what was written to it. A copy reads no more than that, also when the list is short.
yes('copies of a short list','def grow(n: int[0..12]) -> int[5..9][12]:\n    list out: int[5..9][12] = []\n    for i in range(n):\n        append(out, 5 + i % 5)\n    return out\ndef main(n: int[0..12]) -> int:\n    var a = grow(n)\n    var b = a\n    list c: int[5..9][12] = b\n    return sum(c) * 100 + len(b)\n',[[0],0],[[3],1803],[[12],8112]);
yes('a list is sorted','def sort(a: int[100]):\n    for i in range(1, len(a)):\n        var j = i\n        while j > 0 and a[j - 1] > a[j]:\n            a[j], a[j - 1] = a[j - 1], a[j]\n            j -= 1\ndef main(n: int[0..50], seed: int[0..1000]) -> int:\n    list xs: int[100] = []\n    var s = seed\n    for i in range(n):\n        s = (s * 37 + 11) % 101\n        append(xs, s)\n    sort(xs)\n    var t = 0\n    for x in xs:\n        t = t * 101 + x\n    return t\n',[[5,3],542752481],[[0,0],0]);
yes('a list is searched, before and after pop','halt def find(a: int[1000], x: int) -> int:\n    var lo = 0\n    var hi = len(a)\n    while lo < hi:\n        let mid = (lo + hi) / 2\n        if a[mid] < x:\n            lo = mid + 1\n        else:\n            hi = mid\n    return lo\nhalt def main(n: int[0..200], x: int) -> int:\n    list xs: int[1000] = []\n    for i in range(n):\n        append(xs, i * i)\n    let a = find(xs, x)\n    if len(xs) > 0:\n        let last = pop(xs)\n    return a * 1000 + find(xs, x)\n',[[10,50],8008],[[200,99999999],200199],[[0,-5],0]);
yes('a list has to be long enough','halt def first(a: int[8]) -> int:\n    require len(a) >= 1\n    return a[0] + a[len(a) - 1]\nhalt def main(n: int[0..8]) -> int:\n    list xs: int[8] = []\n    for i in range(n):\n        append(xs, i + 5)\n    if len(xs) >= 1:\n        return first(xs)\n    return 0 - 1\n',[[0],-1],[[1],10],[[8],17]);
yes('a list and recursion','halt def total(a: int[64], i: int) -> int:\n    require i >= 0\n    if i >= len(a):\n        return 0\n    return a[i] + total(a, i + 1)\nhalt def main(n: int[0..64]) -> int:\n    list xs: int[64] = []\n    for i in range(n):\n        append(xs, i * 3)\n    return total(xs, 0)\n',[[0],0],[[64],6048],[[7],63]);
yes('a list of small elements','def fill(a: u8[16], v: u8):\n    for i in range(len(a)):\n        a[i] = v\ndef main(n: int[0..16], v: u8) -> int:\n    list xs: u8[16] = [1, 2]\n    fill(xs, v)\n    for i in range(n):\n        if len(xs) < 16:\n            append(xs, 7)\n    var t = 0\n    for x in xs:\n        t += x\n    return t\n',[[0,9],18],[[16,255],608],[[3,0],21]);
limited(6,'a list and a step limit','mayhalt def steps(a: int[9]) -> int:\n    var n = 27\n    var c = 0\n    if len(a) > 0:\n        n = a[0]\n    while n > 1:\n        if n % 2 == 0:\n            n = n / 2\n        else:\n            n = 3 * n + 1\n        c += 1\n    return c\nmayhalt def main(n: int[0..100000]) -> int:\n    list xs = []\n    append(xs, n)\n    append(xs, n + 1)\n    return steps(xs) + len(xs)\n',[[27],113],[[97],120],[[1],2]);
yes('two lists','def move(a: int[9], b: int[9]):\n    let n = min(len(a), len(b))\n    for i in range(n):\n        a[i], b[i] = b[i], a[i]\ndef main(n: int[0..9]) -> int:\n    list xs = [1, 2, 3]\n    list ys: int[9] = []\n    for i in range(n):\n        append(ys, i + 10)\n    move(xs, ys)\n    var t = 0\n    for x in xs:\n        t = t * 100 + x\n    for y in ys:\n        t = t * 100 + y\n    return t\n',[[0],10203],[[2],1011030102]);
yes('assignment to an element of a list','def main(n: int[0..9]) -> int:\n    list xs = [4, 5, 6]\n    list ys: u8[20] = []\n    for i in range(n):\n        append(ys, i)\n    xs[1] = 50\n    xs[0] += 3\n    xs[0], xs[2] = xs[2], xs[0]\n    for i in range(len(ys)):\n        ys[i] = ys[i] * 2 + 1\n    if n > 3 and len(ys) > n - 1:\n        ys[n - 1] = 200\n    var t = 0\n    for x in xs:\n        t = t * 100 + x\n    for y in ys:\n        t = t * 100 + y\n    return t\n',[[0],65007],[[2],650070103],[[5],650070103050900n]);
no('a snapshot stays as it is','def fill(a: int[16]):\n    for i in range(len(a)):\n        a[i] = 1\ndef main(n: int[0..16]) -> int:\n    list xs: int[16] = [1, 2]\n    snapshot ys = xs\n    fill(ys)\n    return n\n','ImmutableError',7);
no('a snapshot cannot be assigned to','def main(n: int[0..9]) -> int:\n    list xs = [4, 5, 6]\n    snapshot ys = xs\n    ys[0] = n\n    return ys[0]\n','ImmutableError',4);
no('an exact size','def f(a: int[=2]) -> int:\n    return a[0]\ndef main(n: int[0..16]) -> int:\n    list xs = [1, 2]\n    return f(xs)\n','TypeMismatchError',5);
no('a list that can be longer','def f(a: int[4]) -> int:\n    return len(a)\ndef main(n: int[0..16]) -> int:\n    list xs: int[8] = [1, 2]\n    return f(xs)\n','TypeMismatchError',5);
no('the same list twice','def move(a: int[9], b: int[9]):\n    for i in range(min(len(a), len(b))):\n        a[i] = b[i]\ndef main(n: int[0..9]) -> int:\n    list xs = [1, 2, 3]\n    move(xs, xs)\n    return n\n','SharedError',6);
no('an element that a list may not have','def main(n: int[0..9]) -> int:\n    list xs = [4, 5, 6]\n    xs[n] = 1\n    return xs[0]\n','OutOfBoundsError',3);
// ---- main calls itself. All of its calls change one array.
yes('main calls itself','halt def f(a: int[10], n: int) -> int:\n    if n <= 0 or n > len(a):\n        return 0\n    a[n - 1] = a[n - 1] + n\n    let r = f(a, n - 1)\n    return r * 10 + a[0]\n',[[[1,2,3],3],222],[[[99999999999999999999999n,2,3],3],11100000000000000000000000n]);
yes('main calls itself with its arrays exchanged','halt def main(a: int[5], b: int[5], d: int[0..3]) -> int:\n    if d == 0:\n        return sum(a) * 10 + sum(b)\n    let r = main(b, a, d - 1)\n    return r * 2 + len(a)\n',[[[1,2],[4],0],34],[[[1,2],[4],1],88],[[[1,2],[10n**30n],2],4n*10n**30n+124n]);

// ---- A function returns an array: of a fixed size, or as many elements as it takes.
yes('a large array','def f(n: int) -> int[=400]:\n    var a: int[=400] = n\n    a[7] = 1\n    return a\ndef main(n: int) -> int:\n    let a = f(n)\n    var b: int[=400] = f(n + 1)\n    b = f(n + 2)\n    b[0] = 5\n    return a[3] * 100 + a[7] * 10 + b[0] + b[9] + sum(f(n))\n',[[3],1518],[[100],50018]);
yes('a list from a function','def evens(xs: int[100]) -> int[100]:\n    list out = []\n    for x in xs:\n        if x % 2 == 0:\n            append(out, x)\n    return out\ndef main(xs: int[100]) -> int:\n    let ys = evens(xs)\n    var t = 0\n    for y in ys:\n        t = t * 10 + y\n    return t * 10 + len(ys)\n',[[[1,2,3,4,6]],2463],[[[]],0],[[[1]],0]);
yes('through several functions','def upto(n: int) -> int[50]:\n    list out: int[50] = []\n    var i = 0\n    while i < n and len(out) < 50:\n        append(out, i)\n        i += 1\n    return out\ndef twice(xs: int[50]) -> int[50]:\n    list out: int[50] = []\n    for x in xs:\n        append(out, x * 2)\n    return out\ndef sort(a: int[50]):\n    for i in range(1, len(a)):\n        var j = i\n        while j > 0 and a[j - 1] < a[j]:\n            a[j], a[j - 1] = a[j - 1], a[j]\n            j -= 1\ndef both(n: int) -> int[50]:\n    if n < 0:\n        return [1, 2, 3]\n    return twice(upto(n))\ndef main(n: int) -> int:\n    var ys = both(n)\n    sort(ys)\n    if len(ys) < 50:\n        append(ys, 9)\n    var t = 0\n    for y in ys:\n        t = (t * 10 + y) % 100000007\n    for i, y in enumerate(both(n)):\n        t += i * y\n    return t + len(both(n)) + sum(both(n))\n',[[3],4228],[[-4],3236],[[0],9]);
yes('one of two arrays','def f(a: u8[4], b: u8[4], n: int) -> u8[4]:\n    return a if n > 0 else b\ndef g(n: int) -> u8[=3]:\n    return [1, 2, 3] if n > 0 else [4, 5, 6]\ndef flags(n: int[0..9]) -> bool[=10]:\n    var a: bool[=10] = false\n    a[n] = true\n    return a\ndef main(a: u8[4], n: int[0..9]) -> int:\n    let x = g(n)\n    let y = f(a, x, n)\n    let z = flags(n)\n    return len(y) * 1000 + x[0] * 100 + (7 if z[n] else 0) + (len(y) if len(y) == 0 else y[0])\n',[[[9,8],0],3411],[[[9,8],2],2116],[[[],2],107]);
yes('rows that a function returns','def table(n: int) -> int[=9][=9]:\n    var t: int[=9][=9] = 0\n    for i in range(9):\n        for j in range(9):\n            t[i][j] = i * j + n\n    return t\ndef main(n: int) -> int:\n    let t = table(n)\n    return t[3][4]\n',[[0],12],[[5],17]);
yes('a list built by recursion','halt def build(n: int[0..60]) -> int[60]:\n    if n == 0:\n        return []\n    let less = build(n - 1)\n    list out: int[60] = []\n    append(out, n)\n    for x in less:\n        if len(out) < 60:\n            append(out, x)\n    return out\ndef main(n: int[0..60]) -> int:\n    var t = 0\n    for x in build(n):\n        t = (t * 7 + x) % 1000003\n    return t\n',[[0],0],[[3],162]);
yes('copies of an array','def main(xs: int[40]) -> int:\n    var ys = xs\n    list zs = xs\n    let ws = xs\n    if len(ys) > 0:\n        ys[0] = 7\n    if len(zs) < 40:\n        append(zs, 5)\n    var t = 0\n    for a in ys:\n        t = t * 10 + a\n    for a in zs:\n        t = t * 10 + a\n    return t * 10 + len(ws)\n',[[[1,2,3]],72312353],[[[]],50]);
yes('sort returns a new array','def sorted(xs: int[200]) -> int[200]:\n    var a = xs\n    for i in range(1, len(a)):\n        var j = i\n        while j > 0 and a[j - 1] > a[j]:\n            a[j], a[j - 1] = a[j - 1], a[j]\n            j -= 1\n    return a\ndef merge(a: int[200], b: int[200]) -> int[400]:\n    list out: int[400] = []\n    for x in a:\n        append(out, x)\n    for x in b:\n        append(out, x)\n    return out\ndef main(xs: int[200], ys: int[200]) -> int:\n    let m = merge(sorted(xs), sorted(ys))\n    var t = 0\n    for x in m:\n        t = (t * 10 + x) % 1000000007\n    return t\n',[[[3,1,2],[9,8]],12389],[[[],[]],0]);
yes('a copy that fits','def main(xs: int[40]) -> int:\n    if len(xs) > 4:\n        return 0 - 1\n    list ys: int[4] = xs\n    return len(ys)\n',[[[1,2,3]],3],[[[1,2,3,4,5]],-1]);
yes('a list that doubles in a while loop','def main(n: int[0..9]) -> int:\n    list ys = [1]\n    var i = 0\n    while i < 8:\n        list zs = ys\n        for x in zs:\n            append(ys, x)\n        i += 1\n    return len(ys)\n',[[3],256]);
yes('a list that doubles in a for loop','def main(n: int[0..9]) -> int:\n    list ys = [1]\n    for i in range(8):\n        list zs = ys\n        for x in zs:\n            append(ys, x)\n    return len(ys)\n',[[3],256]);
yes('a list takes the elements of another','def odd(xs: int[30]) -> int[30]:\n    list out: int[30] = []\n    for x in xs:\n        if x % 2 != 0:\n            append(out, x)\n    return out\ndef main(xs: int[30]) -> int:\n    list ys: int[30] = xs\n    ys = odd(ys)\n    list zs: int[30] = [5, 5]\n    zs = ys\n    if len(ys) > 1:\n        ys = [1, 2]\n        ys[0] = zs[0]\n    else:\n        ys = []\n    zs = zs\n    var t = 1\n    for a in ys:\n        t = t * 10 + a\n    for a in zs:\n        t = t * 10 + a\n    return t\n',[[[1,2,3,4,5]],112135],[[[]],1],[[[3]],13]);
yes('a record and a short array beside a list','record P:\n    x: int\n    y: int\ndef mid(xs: int[20], n: int) -> P:\n    return P(len(xs) + n, 5)\ndef pair(n: int) -> int[=2]:\n    return [n, n + 1]\ndef main(n: int[0..9]) -> int:\n    list xs = [1, 2, 3]\n    let p = mid(xs, n)\n    let q = pair(p.x)\n    append(xs, p.y)\n    for i in range(2):\n        append(xs, q[i])\n    var t = 0\n    for x in xs:\n        t = t * 10 + x\n    return t\n',[[1],123545],[[0],123534]);
yes('one element of a result','def rev(xs: int[100]) -> int[100]:\n    var ys = xs\n    var i = 0\n    var j = len(ys) - 1\n    while i < j:\n        ys[i], ys[j] = ys[j], ys[i]\n        i += 1\n        j -= 1\n    return ys\ndef two(n: int) -> u8[=2]:\n    return [7, 9]\ndef big(n: int) -> bool[=40]:\n    var b: bool[=40] = false\n    b[3] = n > 1\n    return b\ndef grid(n: int) -> int[=2][=3]:\n    var g: int[=2][=3] = n\n    g[1][2] = 8\n    return g\ndef main(xs: int[100]) -> int:\n    var t = two(1)[1] + two(2)[0] * 100\n    if len(xs) > 2 and xs[0] > 0 and big(len(xs))[3]:\n        t += 1000 * grid(2)[1][2]\n    if not big(1)[3]:\n        t += 10000\n    return t + (two(two(1)[0] - 6)[1] if big(5)[3] else 0)\n',[[[1,3,9]],18718],[[[]],10718]);
yes('functions that call each other and share an array','def even(xs: int[50], i: int[0..50], t: int) -> int:\n    if i >= len(xs):\n        return t\n    return odd(xs, i + 1, t + xs[i])\ndef odd(xs: int[50], i: int[0..50], t: int) -> int:\n    if i >= len(xs):\n        return t\n    xs[i] = 5\n    return even(xs, i + 1, t * 10 - xs[i])\ndef main(xs: int[50]) -> int:\n    return even(xs, 0, 0) * 100 + sum(xs)\n',[[[1,3,9]],1415],[[[]],0]);
yes('a last call that passes on a new array','def go(a: int[50], n: int[0..20]) -> int:\n    if n == 0 or len(a) == 0:\n        return sum(a)\n    list b: int[50] = a\n    b[0] = b[0] + n\n    return go(b, n - 1)\ndef main(xs: int[50]) -> int:\n    return go(xs, 5)\n',[[[1,3,9]],28],[[[]],0]);
yes('a last call that swaps arrays','def go(a: int[50], c: int[50], n: int[0..20]) -> int:\n    if n == 0 or len(a) == 0 or len(c) == 0:\n        return sum(a) * 1000 + sum(c)\n    if n % 3 == 0:\n        return go(c, a, n - 1)\n    list b: int[50] = a\n    b[0] = b[0] + n\n    a[0] = a[0] + 1\n    if n % 3 == 1:\n        return go(b, a, n - 1)\n    return go(c, b, n - 1)\ndef main(xs: int[50]) -> int:\n    var ys = xs\n    return go(xs, ys, 11) * 1000000 + sum(xs) * 1000 + sum(ys)\n',[[[1,3,9]],35035014015n],[[[]],0]);
yes('main starts over with a new array','def main(xs: int[50], n: int[0..9]) -> int:\n    if n == 0 or len(xs) == 0:\n        return sum(xs)\n    var ys = xs\n    ys[0] = ys[0] * 2 + n\n    return main(ys, n - 1)\n',[[[1,3,9],4],77],[[[],3],0]);
yes('merge sort','def merge(a: int[64], b: int[64]) -> int[64]:\n    list out: int[64] = []\n    var i = 0\n    var j = 0\n    while (i < len(a) or j < len(b)) and len(out) < 64:\n        if j >= len(b) or i < len(a) and a[i] <= b[j]:\n            append(out, a[i])\n            i += 1\n        else:\n            append(out, b[j])\n            j += 1\n    return out\ndef msort(xs: int[64], d: int[0..7]) -> int[64]:\n    if len(xs) < 2 or d == 0:\n        return xs\n    list l: int[64] = []\n    list r: int[64] = []\n    let m = len(xs) / 2\n    for i, x in enumerate(xs):\n        if i < m:\n            append(l, x)\n        else:\n            append(r, x)\n    return merge(msort(l, d - 1), msort(r, d - 1))\ndef main(xs: int[64]) -> int:\n    var t = 0\n    for x in msort(xs, 7):\n        t = (t * 10 + x) % 1000000007\n    return t\n',[[[5,3,9,1,2]],12359],[[[]],0],[[[2,1]],12]);
yes('prefix sums','def prefix(xs: int[100]) -> int[101]:\n    list p = [0]\n    var s = 0\n    for x in xs:\n        s += x\n        append(p, s)\n    return p\ndef main(xs: int[100]) -> int:\n    let p = prefix(xs)\n    var best = 0\n    var low = 0\n    for v in p:\n        low = min(low, v)\n        best = max(best, v - low)\n    return best\n',[[[1,-3,9,2,-1]],11],[[[]],0]);
yes('bytes without repetitions','def dedup(xs: u8[100]) -> u8[100]:\n    list out: u8[100] = []\n    for x in xs:\n        if len(out) == 0 or out[len(out) - 1] != x:\n            append(out, x)\n    return out\ndef main(xs: u8[100]) -> int:\n    var t = 0\n    for i, x in enumerate(dedup(xs)):\n        t += i * x\n    return t\n',[[[1,1,9,9,2]],13],[[[]],0]);
// How long the list gets depends on itself here, so the count of appends says nothing.
no('a list that doubles too often','def main(n: int[0..99]) -> int:\n    list ys = [1]\n    for i in range(n):\n        list zs = ys\n        for x in zs:\n            append(ys, x)\n    return len(ys)\n','CapacityError',6);
no('a wrong size','def f(n: int) -> int[=400]:\n    var a: int[=300] = n\n    return a\ndef main(n: int) -> int:\n    let a = f(n)\n    return a[0]\n','TypeMismatchError',3);
no('main returns a number','def main(n: int) -> int[10]:\n    return [n]\n','TypeMismatchError',1);
no('more elements than the function returns','def f(xs: int[20]) -> int[10]:\n    return xs\ndef main(xs: int[20]) -> int:\n    return len(f(xs))\n','OutOfBoundsError',2);
no('a copy that may not fit','def main(xs: int[40]) -> int:\n    list ys: int[4] = xs\n    return len(ys)\n','CapacityError',2);

no('an element that may not be there','def f(xs: int[9]) -> int[9]:\n    return xs\ndef main(xs: int[9]) -> int:\n    return f(xs)[0]\n','OutOfBoundsError',4);
no('an element of a number','def f(n: int) -> int:\n    return n\ndef main(n: int) -> int:\n    return f(n)[0]\n','TypeMismatchError',4);
no('one array twice between functions that call each other','def a(xs: int[9], ys: int[9], i: int[0..9]) -> int:\n    if i == 9:\n        return 0\n    return b(xs, ys, i)\ndef b(xs: int[9], ys: int[9], i: int[0..9]) -> int:\n    if i == 9:\n        return 0\n    return a(ys, ys, i + 1)\ndef main(xs: int[9]) -> int:\n    var ys = xs\n    return a(xs, ys, 0)\n','SharedError',8);

// ---- Refused, with the reason at the right place.
const one='def f(a: int[5], b: int[5]):\n    if len(a) > 0:\n        a[0] = 1\n';
no('the same array twice',one+'def main(xs: int[5]) -> int:\n    f(xs, xs)\n    return 0\n','SharedError',5);
yes('the same array twice, only read','def f(a: int[5], b: int[5]) -> int:\n    return len(a) + len(b)\ndef main(xs: int[5]) -> int:\n    return f(xs, xs)\n',[[[1,2]],4]);
no('let','def f(a: int[5]):\n    if len(a) > 0:\n        a[0] = 1\ndef main(n: int) -> int:\n    let a = [1, 2, n]\n    f(a)\n    return a[0]\n','ImmutableError',6);
no('text','def f(a: text):\n    if len(a) > 0:\n        a[0] = 1\ndef main(xs: text) -> int:\n    f(xs)\n    return 0\n','ImmutableError',3);
no('any value','def f(a: int[5]):\n    if len(a) > 0:\n        a[0] = 1000\ndef main(n: int) -> int:\n    var a: int[0..9][=5] = 0\n    f(a)\n    return a[0]\n','TypeMismatchError',6);
no('a value of a function without a result','def f(a: int[5]):\n    if len(a) > 0:\n        a[0] = 4\ndef main(xs: int[5]) -> int:\n    let x = f(xs)\n    return x\n','TypeMismatchError',5);
const inferred='def f(n: int):\n    return n\ndef main(n: int) -> int:\n    f(n)\n    return 0\n';
yes('an inferred result can be discarded',inferred,[[7],0]);
yes('an inferred result can be used',inferred.replace('f(n)\n    return 0','return f(n)'),[[7],7]);
no('the declared result must match',inferred.replace('int):','int) -> bool:'),'TypeMismatchError',2);
no('a missing result','def f(n: int) -> int:\n    if n > 3:\n        return\n    return 2\ndef main(n: int) -> int:\n    return f(n)\n','TypeMismatchError',3);

// ---- Slices, [... for ...], in, max and min of an array, places from the end, pop inside an expression.
const digits='\n    var t = 7\n    for y in ys:\n        t = t * 100 + y\n    return t\n',from9=[9,4,7,1,8];
const list=(name,e,...runs)=>yes(name,'def main(xs: int[20], n: int) -> int:\n    let ys = '+e+digits,...runs.map(([xs,n,want])=>[[xs,n],want.reduce((t,y)=>t*100+y,7)]));
list('a slice','xs[1:4]',[from9,0,[4,7,1]],[[5],0,[]],[[],0,[]],[[1,2],0,[2]]);
list('a slice to the end','xs[2:]',[from9,0,[7,1,8]],[[5],0,[]]);
list('a slice from the start','xs[:2]',[from9,0,[9,4]],[[5],0,[5]]);
list('a slice from the end','xs[-2:]',[from9,0,[1,8]],[[5],0,[5]],[[],0,[]]);
list('a slice up to the end','xs[:-1]',[from9,0,[9,4,7,1]],[[],0,[]],[[3],0,[]]);
list('a slice that ends before it starts','xs[3:1]',[from9,0,[]]);
list('a slice of variable size','xs[abs(n) % 7:]',[from9,2,[7,1,8]],[from9,6,[]],[[1],1,[]]);
list('a comprehension','[x + n for x in xs]',[from9,2,[11,6,9,3,10]],[[],2,[]]);
list('a comprehension with a condition','[x for x in xs if x > n]',[from9,5,[9,7,8]],[from9,50,[]]);
list('a comprehension over a range','[i * 2 for i in range(3, 9, 2)]',[[],0,[6,10,14]]);
list('a comprehension of a slice','[x for x in xs[1:] if x in xs[:2]]',[[4,9,4,5,9],0,[9,4,9]]);
list('one inside the other','[len([y for y in xs if y < x]) for x in xs]',[from9,0,[4,1,2,0,3]]);
const whole=(name,e,...runs)=>yes(name,'def main(xs: int[20], n: int) -> int:\n    '+e+'\n',...runs);
whole('in','return 1 if n in xs else 0',[[from9,7],1],[[from9,3],0],[[[],0],0]);
whole('not in','return 1 if n not in xs else 0',[[from9,7],0],[[from9,3],1]);
whole('in a range','return 1 if n in range(2, 5) else 0',[[[],1],0],[[[],2],1],[[[],4],1],[[[],5],0]);
whole('in some values','return 1 if n in [3, 8, len(xs)] else 0',[[[],8],1],[[[1],1],1],[[[1],2],0]);
whole('max and min of an array','return max(xs) * 100 + min(xs) if len(xs) > 0 else n',[[from9,0],901],[[[-5],0],-505],[[[],4],4]);
whole('the last element','return xs[-1] if len(xs) > 0 else n',[[from9,0],8],[[[],4],4]);
whole('change the last element','var ys = xs\n    if len(ys) > 1:\n        ys[-1] = ys[-2] + 1\n        ys[-2] += 5\n    return sum(ys)',[[from9,0],28],[[[3],0],3]);
whole('pop inside an expression','list st: int[20] = xs\n    var t = 0\n    while len(st) > 1:\n        t = t * 10 + pop(st) * 2 - pop(st)\n    return t',[[[1,2,3,4],0],53],[[[6],0],0]);
whole('truth values','let ok = [x > n for x in xs]\n    var t = 0\n    for o in ok:\n        t = t * 10 + (1 if o else 2)\n    return t',[[from9,5],12121]);
whole('a list from a comprehension','list ys: int[30] = [x * x for x in xs]\n    append(ys, n)\n    return sum(ys)',[[[1,2,3],5],19]);
whole('a list that takes its type from the first append','list ys = []\n    for i in range(5):\n        append(ys, n + i)\n    return ys[4] + len(ys)',[[[],3],12]);
whole('a loop while in','var k = n\n    while k in xs and k < 99:\n        k += 1\n    return k',[[[0,1,2,4],0],3],[[[98,99,100],98],99],[[[],3],3]);
// From left to right: what stands in front of a pop is read before it.
for(const [e,want] of [['len(st) * 100 + pop(st) * 10 + pop(st)',452],['st[len(st) - 1] * 100 + pop(st) * 10 + pop(st)',552],['st[0] - pop(st) * len(st)',-12],['pop(st) + st[0] * pop(st)',11],['max(len(st), pop(st)) + len(st)',8],['sum(st) * 100 + pop(st)',1405],['sum(v * v for v in st) - pop(st) * len(st)',39],['[len(st), pop(st), len(st)][abs(n)]',4],['(7 if len(st) > pop(st) else 9)',9],['abs(st[0] - pop(st) - len(st))',5],['(len(st) << 3) - pop(st)',27]])
 whole('in order: '+e,'list st: int[20] = xs\n    if len(st) < 4 or n != 0:\n        return 0\n    return '+e,[[[3,4,2,5],0],want]);
{const inc='def inc(a: int[20]) -> int:\n    if len(a) > 0:\n        a[0] += 1\n        return a[0]\n    return 0\n',s=e=>inc+'def main(xs: int[20], n: int) -> int:\n    list st: int[20] = xs\n    if len(st) < 2:\n        return 0\n    return '+e+'\n';
 yes('in order, with a call that changes the list',s('st[0] * 1000 + inc(st) * 10 + pop(st)'),[[[3,4,2,5],0],3045]);yes('in order, with a call in a written array',s('st[0] * 10 + [inc(st), 1][0]'),[[[3,4,2,5],0],34]);yes('in order, with a choice at the end',s('st[0] * 1000 + inc(st) * 10 + (st[0] if n > 0 else 1)'),[[[3,4,2,5],0],3041],[[[3,4,2,5],1],3044]);}
no('a returned list may be shorter than what went in','def f(a: int[9]) -> int[9]:\n    return [v for v in a if v > 0]\ndef main(xs: int[9], n: int) -> int:\n    let b = f(xs)\n    var t = 0\n    for i in range(len(xs)):\n        t += b[i]\n    return t\n','OutOfBoundsError',7);
// A long function with loops that take a lot of effort. The rest of it is still looked at.
{const long=last=>`def put(q: int[60], v: int) -> bool:
    if v in q:
        return false
    if len(q) < 60:
        append(q, v)
    return true
def find(q: int[60], v: int) -> int:
    while len(q) > 0:
        for i in range(2):
            if len(q) > i and q[i] == v:
                return i
        if pop(q) < v:
            return len(q)
    return -1
def main(xs: int[12], n: int) -> int:
    var t = 1
    var z = 0
    var b = xs
    if len(b) > 2:
        b[-1] = b[-2] + n
    for k in [v * 2 + 3 for v in b if v > n]:
        t = (t * 31 + ((((1 if any(v == n for v in xs if v % 2 != 0) else n) - t) - k) - k)) % 100003
    list s: int[60] = [t, 1]
    for w in xs:
        z += 1
        t = (t * 3 + find(s, w)) % 1009
        if put(s, sum(s)):
            t += s[0] if len(s) > 0 else 7
    list r: int[60] = [2, t]
    for w in xs:
        if len(r) > 1 and w % 3 == 0:
            append(r, w)
    return ${last}
`;yes('a long function',long('t'),[[[3,1,2],1],95],[[[],4],1]);no('a long function that may go wrong',long('10 / (1 - z)'),'DivideByZeroError');}
whole('in order, assigned','list st: int[20] = xs\n    if len(st) < 4:\n        return 0\n    st[len(st) - 2] += pop(st)\n    st[0], st[1] = st[1], pop(st)\n    append(st, len(st) * 10 + pop(st))\n    return st[0] * 1000 + sum(st)',[[[3,4,2,5],0],4031]);
whole('a loop that pops in its test','list st: int[20] = xs\n    var t = 0\n    while len(st) > 0 and pop(st) > n:\n        t += 1\n    return t * 10 + len(st)',[[[1,5,6,7],5],21],[[[9],5],10],[[[],5],0]);
whole('in, only where it is asked for','return 1 if n > 0 and n <= len(xs) and xs[n - 1] in xs[1:] else 0',[[[1,2,3],1],0],[[[1,2,3],3],1],[[[1],9],0],[[[4,4],1],1]);
limited(15,'one name for lists in several branches','mayhalt def main(xs: int[20], n: int) -> int:\n    var t = 0\n    if n > 3:\n        let ys = xs[1:]\n        t += sum(ys)\n    elif n > 1:\n        list ys: int[30] = xs\n        append(ys, 1)\n        t += len(ys)\n    else:\n        let ys = 5\n        t += ys\n    for ys in xs:\n        t += ys * 10\n    while t in xs:\n        t += 1\n        if t == 3:\n            break\n    let zs = [x for x in xs if x > t]\n    var ys = xs\n    return t * 100 + len(zs) * 10 + len(ys)\n',[[[1,2],1],3502],[[[1,2],2],3302],[[[1,2],4],3202]);
yes('a list in a loop starts again in each trip','def main(xs: int[20], n: int[0..50]) -> int:\n    var k = 0\n    var t = 0\n    while k < n:\n        let ys = [x + k for x in xs]\n        var zs: int[=20] = 0\n        for i in range(len(ys)):\n            zs[i] = ys[i]\n        t += sum(zs)\n        k += 1\n    return t\n',[[[1,2],3],15]);
yes('small elements','def main(xs: u8[20], n: int) -> int:\n    let ys = [x for x in xs if x > 200]\n    return sum(ys) + max(xs[:3]) if len(xs) > 2 else 0\n',[[[255,1,3,201],0],711]);
yes('two lists read together','def main(xs: int[9]) -> int:\n    list ys: int[9] = xs\n    var t = 0\n    for y in ys:\n        for z in ys:\n            t = t * 3 + y - z\n    return t\n',[[[1,2]],-6]);
no('a slice that may start before the first element','def main(xs: int[9], n: int) -> int:\n    return sum(xs[n:])\n','OutOfBoundsError',2);
no('a slice with a step','def main(xs: int[9]) -> int:\n    return sum(xs[::2])\n','SyntaxError',2);
no('the last element of what may be empty','def main(xs: int[9]) -> int:\n    return xs[-1]\n','OutOfBoundsError',2);
yes('a loop while in ends','halt def main(xs: int[20], n: int[0..50]) -> int:\n    var k = n\n    while k in xs and k < 99:\n        k += 1\n    return k\n',[[[3,4],3],5]);
no('the largest of none','def main(xs: int[9]) -> int:\n    return max(xs)\n','OutOfBoundsError',2);
no('an unknown name in a comprehension','def main(xs: int[9]) -> int:\n    return sum([y for x in xs])\n','NameError',2);
no('the name of a comprehension outside it','def main(xs: int[9]) -> int:\n    let ys = [x for x in xs]\n    return x\n','NameError',3);

// ---- How long a returned list is, found without a word about it.
const same=(name,body,...runs)=>yes(name,body+'def main(xs: int[64]) -> int:\n    let r = f(xs)\n    return r[len(xs) - 1] if len(xs) > 0 else 0\n',...runs);
same('as long: reversed','def f(xs: int[64]) -> int[64]:\n    var out = xs\n    for i in range(len(xs)):\n        out[len(xs) - 1 - i] = xs[i]\n    return out\n',[[from9],9]);
same('as long: each element','def f(xs: int[64]) -> int[64]:\n    return [x * 2 for x in xs]\n',[[from9],16]);
same('as long: written down','def f(xs: int[64]) -> int[64]:\n    ensure len(result) == len(xs)\n    list out: int[64] = []\n    for x in xs:\n        append(out, x + 1)\n    return out\n',[[from9],9]);
same('as long: by induction','def f(xs: int[64]) -> int[64]:\n    if len(xs) < 2:\n        return xs\n    let rest = f(xs[1:])\n    list out: int[64] = [xs[0]]\n    for x in rest:\n        append(out, x)\n    return out\n',[[from9],8]);
const mergesort='def sort(xs: int[64]) -> int[64]:\n    if len(xs) < 2:\n        return xs\n    let m = len(xs) / 2\n    let a = sort(xs[:m])\n    let b = sort(xs[m:])\n    list out: int[64] = []\n    var i = 0\n    var j = 0\n    while i < len(a) or j < len(b):\n        if j >= len(b) or i < len(a) and a[i] <= b[j]:\n            append(out, a[i])\n            i += 1\n        else:\n            append(out, b[j])\n            j += 1\n    return out\n';
yes('merge sort',mergesort+'def main(xs: int[64]) -> int:\n    var t = 0\n    for x in sort(xs):\n        t = t * 10 + x\n    return t\n',[[[5,3,9,1,2]],12359],[[[]],0],[[[2,1]],12]);
yes('a bound that the result keeps','def big(xs: int[64]) -> int:\n    ensure result <= len(xs)\n    var c = 0\n    for x in xs:\n        if x > 5:\n            c += 1\n    return c\ndef main(xs: int[64]) -> int:\n    let n = big(xs)\n    return xs[n - 1] if n > 0 else 0\n',[[from9],7]);
no('a filter may be shorter','def f(xs: int[64]) -> int[64]:\n    return [x for x in xs if x > 0]\ndef main(xs: int[64]) -> int:\n    let r = f(xs)\n    return r[len(xs) - 1] if len(xs) > 0 else 0\n','OutOfBoundsError',5);
no('one path is shorter','def f(xs: int[64]) -> int[64]:\n    if len(xs) > 40:\n        return xs[1:]\n    return xs\ndef main(xs: int[64]) -> int:\n    let r = f(xs)\n    return r[len(xs) - 1] if len(xs) > 0 else 0\n','OutOfBoundsError',7);
no('a false length','def f(xs: int[64]) -> int[64]:\n    ensure len(result) == len(xs) + 1\n    return xs\ndef main(xs: int[64]) -> int:\n    return len(f(xs))\n','UnprovedError',2);
no('a number that is more than the length','def f(xs: int[10]) -> int:\n    ensure result <= len(xs)\n    return 11\ndef main(xs: int[10]) -> int:\n    return f(xs)\n','UnprovedError',2);
no('a count that is more than the length','def f(xs: int[10]) -> int:\n    ensure result <= len(xs)\n    var n = 0\n    for x in xs:\n        if x > 0:\n            n += 2\n    return n\ndef main(xs: int[10]) -> int:\n    return f(xs)\n','UnprovedError',2);
no('the elements of the result in ensure','def f(xs: int[64]) -> int[64]:\n    ensure result == 3\n    return xs\ndef main(xs: int[64]) -> int:\n    return len(f(xs))\n','TypeMismatchError',2);
no('a merge that takes one too many',mergesort.replace('list out: int[64] = []','list out: int[64] = [0]')+'def main(xs: int[64]) -> int:\n    return len(sort(xs))\n','CapacityError');

// ---- What was known about an array before the call is not known after it.
const put='def put(a: int[=3], n: int):\n    a[1] = n\n';
for(const [name,body,line] of [['a fill','    var a: int[=3] = 2\n    put(a, n)\n    return 100 / a[1]\n',6],['a test','    var a: int[=3] = 2\n    if a[1] != 0:\n        put(a, n)\n        return 100 / a[1]\n    return 2\n',7],
 ['a loop','    var a: int[=3] = 2\n    var t = 0\n    for i in range(3):\n        t += 100 / a[1]\n        put(a, n)\n    return t\n',7],['a name','    var a: int[=3] = 2\n    let x = a[1]\n    put(a, n)\n    return 100 / (a[1] - x + 1)\n',7]])no('after a call, '+name,put+'def main(n: int) -> int:\n'+body,'DivideByZeroError',line);
no('an input read twice',put+'def main(a: int[=3], n: int) -> int:\n    let x = a[1]\n    put(a, n)\n    return 100 / (a[1] - x + 1)\n','DivideByZeroError',6);
no('an input written in place','def main(a: int[=3], n: int) -> int:\n    let x = a[1]\n    a[1] = n\n    return 100 / (a[1] - x + 1)\n','DivideByZeroError',4);
yes('an input that nobody changes','def main(a: int[=3], n: int) -> int:\n    let x = a[1]\n    return 100 / (a[1] - x + 1)\n',[[[1,2,3],1],100]);
no('an index','def put(a: int[=3], n: int):\n    a[0] = n\ndef main(n: int) -> int:\n    var a: int[=3] = 1\n    put(a, n)\n    return a[a[0]]\n','OutOfBoundsError',6);
yes('an index that stays in its range','def put(a: int[0..2][=3], n: int):\n    a[0] = abs(n) % 3\ndef main(n: int) -> int:\n    var a: int[0..2][=3] = 1\n    put(a, n)\n    return a[a[0]] * 10 + a[0]\n',[[5],12]);
// A loop whose end depends on what a function writes.
no('halting on what a call writes','def put(a: int[=1], n: int):\n    a[0] = n\nhalt def main(n: int) -> int:\n    var a: int[=1] = 1\n    while a[0] != 0:\n        put(a, n)\n    return 1\n','UnboundedError');
{const d=decide('def put(a: int[=1], n: int):\n    a[0] = n\ndef main(n: int[0..9]) -> int:\n    var a: int[=1] = 1\n    var c = 0\n    while a[0] != 0:\n        put(a, n)\n        c += 1\n    return c\n');
 ok(d.ok&&d.verdict==='depends','the halting machine sees what a call writes: '+d.verdict);for(const x of d.halts)ok(!x.args||x.args.every(a=>String(a)==='0'),'only 0 halts')}
// ---- Time and memory. An array belongs to the function that made it, also while another one writes to it.
// An element that grows in a function is known to have grown: 3, 9, 81 and so on, twice as long each time.
{const src='halt def square(a: int[=2]):\n    a[0] = a[0] * a[0]\nhalt def main(n: int[0..12]) -> int:\n    var a: int[=2] = 3\n    for i in range(n):\n        square(a)\n    return a[0]\n',fns=E.compile(src),M={};V.execute(fns,[12n],{meter:M});
 let r=null;try{r=C.analyze(fns.at(-1),n=>fns.find(f=>f.name===n),E.decl)}catch(e){if(!(e instanceof C.Unknown))throw e}
 ok(M.steps>3000&&(!r||M.steps<=C.evaluate(r.time,()=>12n)),'a call that squares an element',M.steps,r&&C.evaluate(r.time,()=>12n))}
// The same in a function that calls itself with an array of its own.
{const src='halt def f(a: int[=3], n: int[0..12]) -> int:\n    if n == 0:\n        return a[0]\n    var b: int[=3] = 1\n    b[0] = a[0] * a[0]\n    return f(b, n - 1) + 1\nhalt def main(x: int, n: int[0..12]) -> int:\n    var a: int[=3] = x\n    return f(a, n)\n',fns=E.compile(src),M={};V.execute(fns,[9n,12n],{meter:M});
 let r=null;try{r=C.analyze(fns.at(-1),n=>fns.find(f=>f.name===n),E.decl)}catch(e){if(!(e instanceof C.Unknown))throw e}
 ok(M.steps>3000&&(!r||M.steps<=C.evaluate(r.time,()=>12n)),'a recursive call that squares an element',M.steps,r&&C.evaluate(r.time,()=>12n))}
{const src='halt def fill(a: int[1000], x: int):\n    for i in range(len(a)):\n        a[i] = x ** 8\nhalt def main(n: int) -> int:\n    var a: int[=100] = 0\n    fill(a, n)\n    fill(a, 1)\n    return a[5]\n',fns=E.compile(src),r=C.analyze(fns.at(-1),n=>fns.find(f=>f.name===n),E.decl);
 for(const n of [3n,1n<<200n,-(1n<<3000n)]){const M={};V.execute(fns,[n],{meter:M});const size=()=>n<0n?-n:n;ok(M.steps<=C.evaluate(r.time,size)&&M.peak<=C.evaluate(r.space,size),'the limits hold for',String(n).length,'digits');
  if(n>3n||n<0n)ok(M.peak>=200,'the longer elements count:',M.peak)}}
{const src='halt def fill(a: int[1000], x: int):\n    for i in range(len(a)):\n        a[i] = x ** 8\n',fns=E.compile(src),r=C.analyze(fns.at(-1),n=>fns.find(f=>f.name===n),E.decl),M={},n=1n<<4000n,xs=Array(500).fill(1n);V.execute(fns,[xs,n],{meter:M});
 const size=t=>t.startsWith('len')?500n:t.startsWith('largest')?1n:n;ok(M.peak<=C.evaluate(r.space,size)&&M.steps<=C.evaluate(r.time,size),'an array from outside that grows',M.peak,C.evaluate(r.space,size));ok(M.peak>=500,'and it did grow')}
{const r=R.check(quick+'halt def main(xs: int[1000]) -> int:\n    sort(xs, 0, len(xs) - 1)\n    return 0\n');ok(r.ok,'quicksort halts for every input')}
// ---- The version for ordinary sizes does not promise more about the elements than holds.
{const f=E.compile('def put(a: int[10], n: int):\n    if len(a) > 0:\n        a[0] = n * n * n\ndef main(a: int[10], n: int) -> int:\n    put(a, n)\n    return sum(a)\n');ok(f.at(-1).params[0].changed&&!f.at(-1).params[0].keeps,'the elements may leave their range');
 const g=E.compile(quick+'def main(xs: int[1000]) -> int:\n    sort(xs, 0, len(xs) - 1)\n    return 0\n');ok(g[0].params[0].changed&&g[0].params[0].keeps&&g[1].params[0].keeps,'a sort only moves the elements')}

// ---- A function that appends to the list of its caller, takes from it or empties it.
{const heap=`def push(h: int[50], x: int):
    append(h, x)
    var i = len(h) - 1
    while i > 0 and h[(i - 1) / 2] > h[i]:
        h[(i - 1) / 2], h[i] = h[i], h[(i - 1) / 2]
        i = (i - 1) / 2

def take(h: int[50]) -> int:
    require len(h) > 0
    let best = h[0]
    let last = pop(h)
    if len(h) == 0:
        return best
    h[0] = last
    var i = 0
    while 2 * i + 1 < len(h):
        var c = 2 * i + 1
        if c + 1 < len(h) and h[c + 1] < h[c]:
            c += 1
        if h[i] <= h[c]:
            return best
        h[i], h[c] = h[c], h[i]
        i = c
    return best

def main(xs: int[50]) -> int:
    list h: int[50] = []
    for x in xs:
        push(h, x)
    var t = 0
    while len(h) > 0:
        t = t * 10 + take(h)
    return t
`;
 yes('a heap from two functions',heap,...[[3,1,2,9,1],[],[5],[2,2,1],[9,8,7,6,5,4,3,2,1,0,5]].map(x=>[[x],Number([...x].sort((a,b)=>a-b).join('')||0)]));
 no('take without its requirement',heap.replace('while len(h) > 0:','for i in range(3):'),'RangeError');no('push without room',heap.replace('list h: int[50]','list h: int[49]'),'CapacityError');
 yes('a new element, or none',`def add_new(q: int[10], seen: bool[=10], v: int[0..9]) -> bool:
    if seen[v]:
        return false
    seen[v] = true
    append(q, v)
    return true
def main(xs: int[0..9][100]) -> int:
    var seen: bool[=10] = false
    list q: int[10] = []
    var n = 0
    for x in xs:
        if add_new(q, seen, x):
            n += 1
    return n * 100 + len(q)
`,...[[3,1,2,9,1],[],[0,0],[9,8,7,6,5,4,3,2,1,0,5]].map(x=>[[x],new Set(x).size*101]));
 const find=(q,v)=>{const i=q.indexOf(v);if(i>=0){q.length=0;return i}if(v>100)return -1;if(q.length<=8)q.push(v,v+1);return -1};
 yes('returns inside loops, and a call inside a call',`def find(q: int[10], v: int) -> int[-1..9]:
    for i in range(10):
        for j in range(i + 1):
            if i < len(q) and q[i] == v and j == i:
                clear(q)
                return i
    if v > 100:
        return -1
    append_two(q, v)
    return -1
def append_two(q: int[10], v: int):
    if len(q) > 8:
        return
    append(q, v)
    append(q, v + 1)
def main(n: int) -> int:
    list q: int[10] = [5, 6, 7]
    let a = find(q, n)
    let b = find(q, n + 1) + find(q, 6) * 10
    return a * 10000 + b * 100 + len(q)
`,...[6,9,200,5,7,4,100].map(n=>{const q=[5,6,7],a=find(q,n),b=find(q,n+1)+find(q,6)*10;return [[n],a*10000+b*100+q.length]}));
 yes('a return out of two loops','def pair(q: int[9], n: int) -> int:\n    for i in range(3):\n        for j in range(3):\n            if i * j == n and len(q) < 9:\n                append(q, i)\n                return i * 10 + j\n    return -1\ndef main(n: int) -> int:\n    list q: int[9] = []\n    let a = pair(q, n)\n    return a * 10 + len(q)\n',[[0],1],[[1],111],[[2],121],[[3],-10],[[4],221]);
 yes('in tests',`def push(q: int[100], x: int) -> bool:
    append(q, x)
    return true
def main(n: int) -> int:
    list q: int[100] = []
    if n > 3 and push(q, 1) or push(q, 2):
        return q[0]
    while len(q) < 5 and push(q, 9):
        pass
    let a = [push(q, 3), false]
    return len(q) + (1 if a[0] else 0)
`,...[4,0].map(n=>[[n],n>3?1:2]));
 const two='def put(q: int[9], x: int) -> int:\n    append(q, x)\n    return len(q)\n';
 yes('in tests that go on',two+'def main(n: int) -> int:\n    list q: int[9] = []\n    var t = 0\n    if n > 3 and put(q, 1) == 1:\n        t = 1\n    while len(q) < 5 and put(q, 9) < n:\n        t += 10\n    let a = put(q, 7) * 100 + put(q, 8)\n    return t * 10000 + a * 10 + q[0]\n',
  ...[0,3,5,9].map(n=>{const q=[],put=x=>q.push(x);let t=0;if(n>3&&put(1)===1)t=1;while(q.length<5&&put(9)<n)t+=10;const a=put(7)*100+put(8);return [[n],t*10000+a*10+q[0]]}));
 yes('the names of the caller stay its own','def f(q: int[9], x: int):\n    let t = x * 2\n    for i in range(2):\n        append(q, t + i)\ndef main(n: int) -> int:\n    let t = 5\n    let x = 7\n    let i = 9\n    list q: int[9] = []\n    f(q, t)\n    f(q, x + i)\n    return t * 1000000 + x * 100000 + i * 10000 + q[1] * 100 + q[3]\n',[[0],5791133]);
 yes('a list for one that takes an array too','def f(q: int[9], xs: int[9], a: int[=2]):\n    for x in xs:\n        if len(q) < 9:\n            append(q, x + a[0])\n    a[0] += 1\ndef main(xs: int[9]) -> int:\n    list q: int[9] = []\n    var a: int[=2] = 0\n    f(q, xs, a)\n    f(q, xs, a)\n    return sum(q) * 10 + a[0]\n',[[[1,2]],82],[[[]],2]);
 yes('an array comes back','def cut(q: int[9]) -> int[9]:\n    let old = q\n    clear(q)\n    append(q, 1)\n    return old\ndef main(n: int) -> int:\n    list q: int[9] = [n, 4]\n    let a = cut(q)\n    return a[0] * 100 + a[1] * 10 + len(q)\n',[[3],341]);
 no('a range of the result',two.replace('-> int','-> int[0..3]')+'def main(n: int) -> int:\n    list q: int[9] = [1, 2, 3]\n    return put(q, 1)\n','RangeError');
 no('an array from outside','def f(q: int[9]):\n    append(q, 1)\ndef main(xs: int[9]) -> int:\n    f(xs)\n    return 0\n','TypeMismatchError');
 no('an array of a fixed size','def f(q: int[=9]):\n    append(q, 1)\ndef main(n: int) -> int:\n    return 0\n','ImmutableError',2);
 no('a list that is read-only','def f(q: int[9]):\n    append(q, 1)\ndef main(n: int) -> int:\n    let q = [1, 2]\n    f(q)\n    return 0\n','TypeMismatchError',5);
 no('the same list twice','def f(q: int[9], r: int[9]):\n    append(q, len(r))\ndef main(n: int) -> int:\n    list q: int[9] = []\n    f(q, q)\n    return 0\n','SharedError',5);
 yes('it calls itself','def f(q: int[9], n: int):\n    if n > 0 and len(q) < 9:\n        append(q, n)\n        f(q, n - 1)\ndef main(n: int) -> int:\n    list q: int[9] = []\n    f(q, n)\n    return 0\n',[[3],0],[[-1],0]);
 // A list that starts with what a function returns has the room and the type that it asks for.
 for(const r of ['int[=3]','int[3]']){const from=(l,most=8)=>'def three(n: int[0..9]) -> '+r+':\n'+(r==='int[3]'?'    list out: int[3] = [8, n, 8]\n':'    var out: int[=3] = 8\n    out[1] = n\n')+'    return out\ndef main(n: int[0..9]) -> int:\n    list q: '+l+' = three(n)\n    if len(q) < '+most+':\n        append(q, n)\n    return len(q) * 100 + sum(q)\n';
  yes('more room than the function gives, '+r,from('int[8]'),[[5],426]);yes('a full list from '+r,from('int[3]',3),[[5],321]);no('less room than the function gives, '+r,from('int[2]',2),'CapacityError',r==='int[3]'?5:6);
  no('a narrower type than the function gives, '+r,from('int[0..3][8]'),'RangeError',r==='int[3]'?5:6)}
 const rows='def main(g: int[=2][=3]) -> int:\n    var h = g\n    h[1][2] += 5\n    let k = h\n    h[0][0] = 9\n    return h[0][0] * 1000 + h[1][2] * 100 + k[0][0] * 10 + g[1][2]\n';
 yes('a copy of all rows',rows,[[[1,2,3,4,5,6]],10116]);no('a copy of all rows that stays as it is',rows.replace('h[0][0] = 9','k[0][0] = 9'),'ImmutableError',5);
 const lone='def f(q: int[9], n: int) -> int:\n    if len(q) < 9:\n        append(q, n)\n    return len(q)\ndef g(q: int[9]):\n    if f(q, 1) > 3:\n        clear(q)\n        return\n    let n = pop(q)\ndef main(n: int) -> int:\n    return n\n';
 yes('nothing calls it',lone,[[3],3]);no('nothing calls it, and it may go wrong',lone.replace('    if len(q) < 9:\n        append','    append').replace('        append','    append'),'CapacityError',2);
 no('a path without a result','def f(q: int[9], n: int) -> int:\n    append(q, 1)\n    if n > 3:\n        return 1\ndef main(n: int) -> int:\n    list q: int[9] = []\n    return f(q, n)\n','MissingReturnError',1);
 no('the list changes while a loop goes through it','def f(q: int[9]):\n    append(q, 1)\ndef main(n: int) -> int:\n    list q: int[9] = [1]\n    for x in q:\n        f(q)\n    return 0\n','ImmutableError');
 yes('halting is proved for the caller',heap.replace('def main','halt def main'),[[[2,1]],12]);
}
// ---- The native code makes a part of an array a place in it, and returns a list where the caller wants it. That must never show.
shared=jobs.length;
{const pick='def last(a: int[20], k: int) -> int:\n    if 0 <= k < len(a):\n        return a[k]\n    return -1\n',bump='def bump(a: int[20]):\n    for i in range(len(a)):\n        a[i] = a[i] + 100\n',m='def main(xs: int[20], n: int) -> int:\n',four=[[1n,2n,3n,4n],2n];
 const three=[[four,null],[[[9n],0n],null],[[[],5n],null],[[Array.from({length:19},(_,i)=>BigInt(i*i)),18n],null]].map(x=>x[0]);
 const by=(name,src,f)=>yes(name,src,...three.map(a=>[a,f(a[0].map(Number),Number(a[1]))]));
 const sum=a=>a.reduce((x,y)=>x+y,0),up=a=>a.map(x=>x+100);
 by('the source changes after the part',bump+m+'    var a = xs\n    let b = a[1:]\n    bump(a)\n    return sum(b) * 1000 + sum(a)\n',x=>sum(x.slice(1))*1000+sum(up(x)));
 by('a call changes the list after a part of it',bump+m.replace('int[20]','int[19]')+'    list a: int[20] = xs\n    append(a, 3)\n    let b = a[1:]\n    bump(a)\n    return sum(b) * 1000 + sum(a)\n',x=>sum([...x,3].slice(1))*1000+sum(up([...x,3])));
 by('the part changes, not the source',bump+m+'    var b = xs[1:]\n    bump(b)\n    return sum(b) * 1000 + sum(xs)\n',x=>sum(up(x.slice(1)))*1000+sum(x));
 by('the source changes in the next trip',m+'    var a = xs\n    var t = 0\n    for i in range(3):\n        let b = a[:2]\n        t = t * 7 + sum(b)\n        if len(a) > 0:\n            a[0] = a[0] + 5\n    return t\n',x=>{let t=0;const a=[...x];for(let i=0;i<3;i++){t=t*7+sum(a.slice(0,2));if(a.length)a[0]+=5}return t});
 by('a copy before the source changes',m+'    var a = xs\n    let old = a\n    if len(a) > 0:\n        a[0] = 50\n    return sum(old) * 1000 + sum(a)\n',x=>sum(x)*1000+sum(x.length?[50,...x.slice(1)]:[]));
 by('a part of a part',pick+m+'    let b = xs[1:]\n    let c = b[1:]\n    return last(c, 0) * 10000 + last(c, n) * 100 + len(c)\n',(x,n)=>{const c=x.slice(2),at=k=>k<c.length?c[k]:-1;return at(0)*10000+at(n)*100+c.length});
 by('a part with nothing in it',pick+m+'    let b = xs[3:2]\n    return last(b, 0) * 100 + len(b) + len(xs[2:2])\n',()=>-100);
 by('a start behind the end',pick+m+'    if n < 0:\n        return 0\n    let b = xs[n + 3:]\n    return last(b, 0) * 100 + len(b)\n',(x,n)=>{const b=x.slice(n+3);return (b.length?b[0]:-1)*100+b.length});
 by('a list grows after a part of it',pick.replace('int[20]','int[40]')+m+'    list a: int[40] = xs\n    let b = a[:3]\n    append(a, 70)\n    append(a, 71)\n    return last(b, 2) * 100000 + sum(a) * 10 + len(b)\n',x=>(x.length>2?x[2]:-1)*100000+(sum(x)+141)*10+Math.min(3,x.length));
 by('a part, then other elements in the same places',m+'    list a: int[40] = xs\n    let b = a[:]\n    clear(a)\n    append(a, 70)\n    return sum(b) * 1000 + sum(a)\n',x=>sum(x)*1000+70);
 const rev='def rev(a: int[20]) -> int[20]:\n    list out: int[20] = []\n    var i = len(a)\n    while i > 0:\n        i -= 1\n        append(out, a[i])\n    return out\n';
 const back=x=>[...x].reverse(),num=a=>a.reduce((t,x)=>t*1000+x,0);
 by('a result that comes from a part of the same list',rev+m+'    list a: int[20] = xs\n    a = rev(a[1:])\n    var t = 0\n    for x in a:\n        t = (t * 31 + x) % 100003\n    return t\n',x=>back(x.slice(1)).reduce((t,y)=>(t*31+y)%100003,0));
 by('a result for the list that it reads',rev+m+'    list a: int[20] = xs\n    a = rev(a)\n    var t = 0\n    for x in a:\n        t = (t * 31 + x) % 100003\n    return t\n',x=>back(x).reduce((t,y)=>(t*31+y)%100003,0));
 by('the returned list goes to one more call',rev+'def twice(a: int[20], n: int) -> int[20]:\n    list out: int[20] = []\n    for x in a:\n        append(out, x + n)\n    if n > 3:\n        return rev(out)\n    return out\n'+m+'    var t = 0\n    for x in twice(xs, n):\n        t = (t * 31 + x) % 100003\n    return t\n',(x,n)=>{let a=x.map(y=>y+n);if(n>3)a=back(a);return a.reduce((t,y)=>(t*31+y)%100003,0)});
 by('a part of the returned list goes to one more call',rev+'def twice(a: int[20], n: int) -> int[20]:\n    list out: int[20] = []\n    for x in a:\n        append(out, x + n)\n    if n > 3:\n        return rev(out[1:])\n    return out\n'+m+'    var t = 0\n    for x in twice(xs, n):\n        t = (t * 31 + x) % 100003\n    return t\n',(x,n)=>{let a=x.map(y=>y+n);if(n>3)a=back(a.slice(1));return a.reduce((t,y)=>(t*31+y)%100003,0)});
 by('a whole array is filled where the caller wants it','def row(n: int, k: int[0..39]) -> int[=40]:\n    var b: int[=40] = 7\n    b[k] = n\n    return b\n'+m+'    var t = 0\n    var c: int[=40] = 0\n    for i in range(3):\n        c = row(n, i * 5)\n        t = (t * 31 + sum(c) * 100 + c[i * 5] + c[5]) % 100003\n    return t\n',(x,n)=>{let t=0;for(let i=0;i<3;i++)t=(t*31+(273+n)*100+n+(i===1?n:7))%100003;return t});
 by('two lists, and one of them is the result',"def two(a: int[20], n: int) -> int[20]:\n    list p: int[20] = []\n    list q: int[20] = []\n    for x in a:\n        append(p, x + 1)\n        append(q, x + 2)\n    if n > 3:\n        return p\n    if n == 2 and len(p) > 0 and len(q) > 0:\n        q[0] = p[0] * 3\n    return q\n"+m+'    var t = 0\n    for x in two(xs, n):\n        t = (t * 31 + x) % 100003\n    return t\n',(x,n)=>{const p=x.map(y=>y+1),q=x.map(y=>y+2);if(n===2&&x.length)q[0]=p[0]*3;return (n>3?p:q).reduce((t,y)=>(t*31+y)%100003,0)});
 by('a part of the result is read before it is returned',"def tail(a: int[20]) -> int[20]:\n    list out: int[20] = []\n    for x in a:\n        append(out, x + 1)\n    return out[1:]\n"+m+'    var t = 0\n    for x in tail(xs):\n        t = (t * 31 + x) % 100003\n    return t\n',x=>x.slice(1).reduce((t,y)=>(t*31+y+1)%100003,0));
 by('small elements for a moment too large',"def f(a: int[20]) -> int[0..9][20]:\n    list out: int[20] = []\n    for x in a:\n        append(out, x * 150)\n    list small: int[0..9][20] = []\n    for x in out:\n        append(small, abs(x) / 100 % 10)\n    return small\n"+m+'    var t = 0\n    for x in f(xs):\n        t = t * 10 + x\n    return t + sum(f(xs))\n',x=>{const d=x.map(y=>BigInt(Math.floor(y*1.5)%10));return d.reduce((t,y)=>t*10n+y,0n)+d.reduce((t,y)=>t+y,0n)});
 const merge='def merge(a: int[20], b: int[20]) -> int[20]:\n    require len(a) + len(b) <= 20\n    list out: int[20] = []\n    var i = 0\n    var j = 0\n    while i < len(a) or j < len(b):\n        if j >= len(b) or i < len(a) and a[i] <= b[j]:\n            append(out, a[i])\n            i += 1\n        else:\n            append(out, b[j])\n            j += 1\n    return out\ndef sort(xs: int[20]) -> int[20]:\n    if len(xs) < 2:\n        return xs\n    let half = len(xs) / 2\n    return merge(sort(xs[:half]), sort(xs[half:]))\n';
 // Lists with room for more than 1024 bytes do not live in the frame of their function.
 yes('merge sort with larger lists',(merge+m).replace(/20/g,'2000')+'    var t = n\n    for x in sort(xs):\n        t = (t * 31 + x) % 100003\n    return t\n',...[[5,3,9,1,2],Array.from({length:50},(_,i)=>i*37%50)].map(x=>[[x.map(BigInt),0n],[...x].sort((p,q)=>p-q).reduce((t,y)=>(t*31n+BigInt(y))%100003n,0n)]));
 yes('merge sort with parts',merge+m+'    var t = n\n    for x in sort(xs):\n        t = t * 100 + x\n    return t\n',...[[5,3,9,1,2],[2,1],[7],[],[4,4,4,1],[9,8,7,6,5,4,3,2,1,10],Array.from({length:20},(_,i)=>i*37%50)].map(x=>[[x.map(BigInt),0n],[...x].sort((p,q)=>p-q).reduce((t,y)=>t*100n+BigInt(y),0n)]));
}

// ---- The native programs, each in a file of its own part, with the checks of the C++ compiler for memory and overflow.
const w=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-arrays-'));
try{
 const lit=x=>typeof x==='string'?'Text('+JSON.stringify(x)+')':Array.isArray(x)?'List{'+x.map(y=>'Z("'+y+'")').join(',')+'}':'Z("'+x+'")',lots=4;
 for(let lot=0;lot<=lots;lot++){
  const seen=new Set();let head='',code='',calls='';
  jobs.forEach((job,i)=>{
   if(lot===lots?i<shared:i%lots!==lot)return;const {e,runs}=job;
   const own=e.code.search(e.fast?/\/\/ Checked scalar path/:/static Answer raptor_t\d+/);
   // Parts of the runtime that only some programs need.
   for(const x of e.code.slice(0,own).split(/\n(?=\n)/))if(!seen.has(x)){seen.add(x);head+=x+'\n'}
   code+='namespace n'+i+' {\n'+e.code.slice(own,e.code.lastIndexOf('__attribute__((hot))')).replace(/^#include.*$/mg,'')+'}\n';
   runs.forEach(([args],k)=>{for(const f of e.fast?['','_exact']:[''])calls+='{uint64_t k=UINT64_MAX;'+args.map((x,j)=>'const auto x'+j+'='+lit(x)+';').join('')+'Answer r=n'+i+'::raptor_t'+i+f+'('+[...args.map((_,j)=>'x'+j),...e.service?['k']:[]].join(',')+');std::cout<<"'+i+' '+k+' "<<(r?r.value.get_str():std::string(r.error))<<"\\n";}'});
  });
  fs.writeFileSync(w+'/p'+lot+'.cpp',head+'#include <stdint.h>\n#include <algorithm>\n#include <vector>\n'+code+'int main(){'+calls+'}');
 }
 // Each generated translation unit contains many programs. Compile one
 // at a time to keep peak memory bounded under both sanitizers.
 const out=[];
 for(let i=0;i<=lots;i++){
  const flags=i===lots?[]:['-fsanitize=undefined,address','-fno-sanitize-recover=all'];
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O1','-w',...flags,'p'+i+'.cpp','-lgmpxx','-lgmp','-o','p'+i],{cwd:w,stdio:'inherit'});
  out.push(...cp.execFileSync(path.join(w,'p'+i),[],{cwd:w,encoding:'utf8',env:{...process.env,ASAN_OPTIONS:'detect_leaks=0'}}).trim().split('\n'));
 }
 const got=new Map();for(const l of out){const [i,k,v]=l.split(' '),at=i+' '+k;got.set(at,[...got.get(at)||[],v])}
 jobs.forEach(({name,e,runs},i)=>runs.forEach(([args,want],k)=>{const g=got.get(i+' '+k)||[];ok(g.length===(e.fast?2:1)*(i<shared?1:2),'native',name,'ran');for(const v of g)ok(v===String(want),'native',name,JSON.stringify(args,(k,v)=>typeof v==='bigint'?String(v):v),'gives',v,'and not',want)}));
}finally{fs.rmSync(w,{recursive:true,force:true})}
console.log('PASS '+checks+' checks of arrays that functions change.');
