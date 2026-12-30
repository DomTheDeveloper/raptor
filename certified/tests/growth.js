// Lists whose length is a power, a number of digits or a distance; hash tables; searches with a stack of their own; and a cache
// that moves its elements. What is accepted runs against JavaScript, and what lacks one place or one free mark stays refused.
const path=require('path'),at=process.argv.indexOf('--src'),src=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]);
const R=require(src+'/engine.js'),V=require(src+'/vm.js'),C=require(src+'/cost.js'),H=require(src+'/halt.js');let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
const P={},no={},big=x=>Array.isArray(x)?x.map(big):BigInt(x),fails=(k,s,codes)=>{const c=R.check(s,{machine:false});ok(!c.ok,k,'is accepted');ok(codes.includes(c.code),k,c.code,c.message);return c};
const ready=new Map(),built=s=>{if(!ready.has(s))ready.set(s,R.compile(s));return ready.get(s)};
const run=(k,s,args,want)=>{const r=V.execute(built(s),args.map(big),{});ok(r.ok&&String(r.value)===String(want),k,JSON.stringify(args),r.code||r.value,'and not',want)};
const folded=s=>s.replace(/    return len\((\w+)\)\n$/,(_,q)=>'    var t = 7\n    for x in '+q+':\n        t = (t * 31 + x + 1) % 1000003\n    return t\n'),fold=xs=>xs.reduce((t,x)=>(t*31+x+1)%1000003,7);
P.hanoi1=`def move(n: int[0..10], a: int, b: int, c: int, out: int[1023]):
    if n > 0:
        move(n - 1, a, c, b, out)
        append(out, a * 3 + b)
        move(n - 1, c, b, a, out)
def main() -> int:
    list out: int[1023] = []
    move(10, 0, 2, 1, out)
    return len(out)
`;
P.hanoil=`def move(n: int[0..10], a: int, b: int, c: int, out: int[1023]) -> int:
    if n == 0:
        return 0
    let x = move(n - 1, a, c, b, out)
    append(out, a * 3 + b)
    return x + move(n - 1, c, b, a, out)
def main(n: int[0..10]) -> int:
    list out: int[1023] = []
    move(n, 0, 2, 1, out)
    return len(out)
`;
P.tree=`def walk(n: int[0..6], out: int[127]):
    append(out, n)
    if n > 0:
        walk(n - 1, out)
        walk(n - 1, out)
def main() -> int:
    list out: int[127] = []
    walk(6, out)
    return len(out)
`;
P.tree3=`def walk(n: int[0..4], out: int[121]):
    append(out, n)
    if n == 0:
        return
    for i in range(3):
        walk(n - 1, out)
def main() -> int:
    list out: int[121] = []
    walk(4, out)
    return len(out)
`;
P.quad=`def quad(x: int, y: int, k: int[0..3], out: int[85]):
    append(out, x * 8 + y)
    if k > 0:
        for i in range(2):
            for j in range(2):
                quad(2 * x + i, 2 * y + j, k - 1, out)
def main(k: int[0..3]) -> int:
    list out: int[85] = []
    quad(0, 0, k, out)
    return len(out)
`;
P.two=`def fib(n: int[0..9], out: int[512]):
    if n < 2:
        append(out, n)
        return
    fib(n - 1, out)
    fib(n - 2, out)
def main(n: int[0..9]) -> int:
    list out: int[512] = []
    fib(n, out)
    return len(out)
`;
P.digitsr=`def digits(n: int[0..999999], out: int[6]):
    if n == 0:
        return
    digits(n / 10, out)
    append(out, n % 10)
def main(n: int[0..999999]) -> int:
    list out: int[6] = []
    digits(n, out)
    return len(out)
`;
P.bitsr=`def twos(n: int[0..1000], out: int[11]):
    append(out, n % 2)
    if n > 1:
        twos(n / 2, out)
def main(n: int[0..1000]) -> int:
    list out: int[11] = []
    twos(n, out)
    return len(out)
`;
P.build=`def build(lo: int[0..20], hi: int[0..20], out: int[20]):
    if lo < hi:
        let mid = (lo + hi) / 2
        append(out, mid)
        build(lo, mid, out)
        build(mid + 1, hi, out)
def main() -> int:
    list out: int[20] = []
    build(0, 20, out)
    return len(out)
`;
P.build2=`def build(lo: int[0..20], hi: int[-1..19], out: int[20]):
    if lo > hi:
        return
    let mid = (lo + hi) / 2
    build(lo, mid - 1, out)
    append(out, mid)
    build(mid + 1, hi, out)
def main() -> int:
    list out: int[20] = []
    build(0, 19, out)
    return len(out)
`;
P.twice=`def down(n: int[0..9], out: int[19]):
    append(out, n)
    if n > 0:
        down(n - 1, out)
        append(out, n)
def main(n: int[0..9]) -> int:
    list out: int[19] = []
    down(n, out)
    return len(out)
`;
P.leaves=`def words(n: int[0..5], w: int, out: int[32]):
    if n == 0:
        append(out, w)
        return
    words(n - 1, 2 * w, out)
    words(n - 1, 2 * w + 1, out)
def main(n: int[0..5]) -> int:
    list out: int[32] = []
    words(n, 0, out)
    return len(out)
`;
// The number of places for which each is still accepted. With one less, a run would have no room for its last element.
// bitsr needs 10, and one more is asked for because 0 has no digits but one element.
const most={hanoi1:1023,hanoil:1023,tree:127,tree3:121,quad:85,digitsr:6,bitsr:11,build:20,build2:20,twice:19,leaves:32};
const room=(s,n)=>s.replace(/out: int\[\d+\]/g,'out: int['+n+']');
for(const [k,n] of Object.entries(most)){ok(R.check(room(P[k],n)).ok,k,'with',n,R.check(room(P[k],n)).message);fails(k+' with one less',room(P[k],k==='bitsr'?9:n-1),['Capacity']);
 if(k!=='bitsr')fails(k+' with an element before',room(P[k],n).replace(/list out: int\[(\d+)\] = \[\]/,'list out: int[$1] = [1]'),['Capacity'])}
fails('two calls with n - 1 and n - 2',room(P.two,54),['Capacity']);
no.two_calls=P.tree.replace('        walk(n - 1, out)\n','        walk(n - 1, out)\n        walk(n - 1, out)\n');no.append_twice=P.tree.replace('    append(out, n)\n','    append(out, n)\n    append(out, n)\n');
no.same_n=P.tree.replace('walk(n - 1, out)','walk(n, out)');no.four=P.tree3.replace('range(3)','range(4)');no.half=P.digitsr.replace('n / 10','n / 5');no.up_to=P.digitsr.replace(/999999/g,'1000000');
no.wide=P.build.replace('build(lo, mid, out)','build(lo, mid + 1, out)');no.both=P.build.replace('build(mid + 1, hi, out)','build(mid, hi, out)');no.after=P.hanoi1.replace('    return len','    append(out, 1)\n    return len');no.again=P.tree.replace('    walk(6, out)\n','    walk(6, out)\n    walk(0, out)\n');
const known=new Set();const changed=(from,all)=>{for(const s of Object.values(from))known.add(s);for(const [k,s] of Object.entries(all)){ok(!known.has(s),k,'changes nothing');known.add(s)}};
changed(P,no);/* A helper that asks for room as well. What is left has to be enough for both. */
no.tree_and_helper=`def walk(n: int[0..6], q: int[127]):
    append(q, n)
    if n > 0:
        walk(n - 1, q)
        walk(n - 1, q)
def both(n: int[0..6], q: int[127]):
    append(q, n)
    if n > 0:
        both(n - 1, q)
        both(n - 1, q)
        walk(n - 1, q)
def main(n: int[0..6]) -> int:
    list q: int[127] = []
    both(n, q)
    return len(q)
`;
no.line_and_helper=`def three(k: int[0..3], q: int[2]):
    if k > 0:
        append(q, k)
        three(k - 1, q)
def both(n: int[0..1], q: int[2]):
    if n == 0:
        return
    append(q, n)
    three(2 * n, q)
    both(n - 1, q)
    both(n - 1, q)
def main(n: int[0..1]) -> int:
    list q: int[2] = []
    both(n, q)
    return len(q)
`;
no.digits_and_helper=`def line(k: int[0..9], q: int[5]):
    if k > 0:
        append(q, k)
        line(k - 1, q)
def twos(n: int[0..31], q: int[5]):
    if n > 0:
        append(q, 1)
        twos(n / 2, q)
def both(n: int[0..31], q: int[5]):
    if n == 0:
        return
    if n < 8:
        append(q, 0)
        both(n / 2, q)
    else:
        line(1, q)
        twos(n - 1, q)
def main(n: int[0..31]) -> int:
    list q: int[5] = []
    both(n, q)
    return len(q)
`;
for(const [k,s] of Object.entries(no))fails(k,s,['Capacity','Unbounded','Range','Precondition']);
// Against JavaScript.
const lists={
 hanoil:n=>{const o=[],go=(n,a,b,c)=>{if(n){go(n-1,a,c,b);o.push(a*3+b);go(n-1,c,b,a)}};go(n,0,2,1);return o},
 quad:n=>{const o=[],go=(x,y,k)=>{o.push(x*8+y);if(k)for(let i=0;i<2;i++)for(let j=0;j<2;j++)go(2*x+i,2*y+j,k-1)};go(0,0,n);return o},
 two:n=>{const o=[],go=n=>{if(n<2)o.push(n);else{go(n-1);go(n-2)}};go(n);return o},
 twice:n=>{const o=[],go=n=>{o.push(n);if(n){go(n-1);o.push(n)}};go(n);return o},
 leaves:n=>{const o=[],go=(n,w)=>{if(n){go(n-1,2*w);go(n-1,2*w+1)}else o.push(w)};go(n,0);return o},
 digitsr:n=>n?[...String(n)].map(Number):[],bitsr:n=>[...n.toString(2)].reverse().map(Number)};
for(const [k,f] of Object.entries(lists))for(const n of {hanoil:[0,1,2,7,10],quad:[0,1,2,3],digitsr:[0,1,9,10,99,100,99999,100000,999999],bitsr:[0,1,2,3,511,512,1000]}[k]||[0,1,2,4,5])run(k,folded(P[k]),[n],fold(f(n)));
{const o=[],go=(l,h)=>{if(l<h){const m=l+h>>1;o.push(m);go(l,m);go(m+1,h)}};go(0,20);run('build',folded(P.build),[],fold(o))}
{const o=[],go=n=>{o.push(n);if(n)for(let i=0;i<3;i++)go(n-1)};go(4);run('tree3',folded(P.tree3),[],fold(o))}
// Run alone, such a function starts only where there is the room, and then it ends without a fault.
for(const [k,args,sizes] of [['tree',n=>[n],[0,1,2,5,6]],['leaves',n=>[n,0],[0,3,5]],['digitsr',n=>[n],[0,1,9,10,99,100,999999]],['twice',n=>[n],[0,1,9]],['two',n=>[n],[0,1,5,9]],['bitsr',n=>[n],[1,2,3,4,1000]],['quad',n=>[1,1,n],[0,1,2,3]]]){
 const f=R.compile(P[k]).slice(0,1),cap=Number(/out: int\[(\d+)\]/.exec(P[k])[1]);ok(f[0].pacts.some(j=>j.pre),k,'asks');let yes=0,not=0;
 for(const n of sizes)for(const from of new Set([0,1,2,3,cap>>1,cap-3,cap-2,cap-1,cap].filter(x=>x>=0&&x<=cap))){const r=V.execute(f,[...args(n).map(BigInt),Array(cap).fill(0n),BigInt(from)],{});ok(r.ok||r.code==='Invalid',k,n,from,r.code);r.ok?yes++:not++}
 ok(yes&&not,k,'has both',yes,not);
}
{const s='def grow(n: int, out: int[7]):\n    append(out, 1)\n    if n > 0:\n        grow(n - 1, out)\n        grow(n - 1, out)\ndef main() -> int:\n    list out: int[7] = []\n    grow(2, out)\n    return len(out)\n',f=R.compile(s).slice(0,1),go=n=>V.execute(f,[n,Array(7).fill(0n),0n],{});ok(go(2n).ok,'grow');for(const n of [3n,4096n,10n**30n]){const r=go(n);ok(!r.ok&&r.code==='Invalid','a large n',r.code)}}
// How long they take is known, and no run takes more.
for(const k of ['hanoil','tree3','quad','digitsr','build','leaves']){const f=C.study(P[k],{budget:300,beyond:false}).functions;ok(f.every(x=>x.both.time.limit!=null),k,'no limit');for(const x of f)for(const p of x.points||[])ok(p.steps<=p.limit&&p.words<=p.room,k,p.steps,p.limit)}
// n - 1 is at most 3/4 of n while n is at most 4. That is no reason to say n^3.8 and not 3^n.
{const f=C.study(P.tree3,{budget:300,beyond:false}).functions[0];ok(f.time==='O(3^n)','tree3 takes',f.time)}
/* Hash tables. The search goes round the table and stops at a free place or at the key. There is always one free place left,
   since every key takes one and there are fewer keys than places, and the step has to reach every place. */
const T={},not={};
T.while_two=`halt def main(xs: int[0..999][=20]) -> int:
    var keys: int[=64] = -1
    var n = 0
    for x in xs:
        var i = x % 64
        while keys[i] != -1 and keys[i] != x:
            i = (i + 1) % 64
        if keys[i] == -1:
            keys[i] = x
            n += 1
    return n
`;
T.to_zero=`halt def main(xs: int[0..999][=20]) -> int:
    var keys: int[=64] = -1
    for x in xs:
        var i = x % 64
        while keys[i] != -1 and keys[i] != x:
            i += 1
            if i == 64:
                i = 0
        keys[i] = x
    var n = 0
    for k in keys:
        if k >= 0:
            n += 1
    return n
`;
T.with_break=`halt def main(xs: int[0..999][=20]) -> int:
    var keys: int[=64] = -1
    var vals: int[=64] = 0
    var hits = 0
    for x in xs:
        var i = (x * 7) % 64
        while keys[i] >= 0:
            if keys[i] == x:
                hits += 1
                break
            i = (i + 5) % 64
        keys[i] = x
        vals[i] += 1
    return hits + max(vals)
`;
T.down=`halt def main(xs: int[0..999][=20]) -> int:
    var keys: int[=64] = -1
    var hits = 0
    for x in xs:
        var i = x % 64
        while keys[i] != -1:
            if keys[i] == x:
                hits += 1
                break
            if i == 0:
                i = 63
            else:
                i -= 1
        keys[i] = x
    return hits
`;
T.sixty_three=T.while_two.replace('[=20]','[=63]');T.sixty_four=T.while_two.replace('[=20]','[=64]');T.by_three=T.while_two.replace('i + 1','i + 3');T.back=T.while_two.replace('i + 1','i + 63');
not.sixty_five=T.while_two.replace('[=20]','[=65]');not.even_step=T.while_two.replace('i + 1','i + 2');not.no_step=T.while_two.replace('i + 1','i + 64');not.or=T.while_two.replace('-1 and','-1 or');not.one_place_short=T.while_two.replace('(i + 1) % 64','(i + 1) % 63');
not.fills=T.while_two.replace('            i = (i + 1) % 64\n','            i = (i + 1) % 64\n            keys[i] = 3\n');not.full=T.while_two.replace('] = -1','] = 5');not.stays=T.with_break.replace('                break\n            i','            else:\n                i').replace('                i = (i','                i = (i');
not.wraps_early=T.to_zero.replace('i == 64','i == 60');not.other_key=T.while_two.replace('keys[i] != x','keys[0] != x').replace('keys[i] != -1 and','keys[1] != -1 and');not.sometimes=T.while_two.replace('            i = (i + 1) % 64\n','            if n < 9:\n                i = (i + 1) % 64\n');not.two_taken=T.to_zero.replace('        keys[i] = x\n','        keys[i] = x\n        keys[(i + 1) % 64] = x\n').replace('[=20]','[=40]');not.even_break=T.with_break.replace('i + 5','i + 4');
not.goes_back_early=T.to_zero.replace('i == 64','i == 16').replace('x % 64','x % 16');
// One search only, on a table that is known. It writes where it has been, it may go on at a free place, or no place holds a 7.
const once=(loop,args='x: int[4..999]')=>`halt def main(${args}) -> int:\n    var keys: int[=64] = -1\n    keys[x % 64] = 5\n    var i = x % 64\n${loop}    return i\n`;
T.once=once('    while keys[i] != -1:\n        i = (i + 1) % 64\n');not.writes=`halt def main(x: int[4..999]) -> int:
    var keys: int[=64] = -1
    keys[x % 64] = 5
    var n = 0
    for y in range(3):
        if keys[y] == -1:
            keys[y] = 9
            n += 1
    var i = x % 64
    while keys[i] != -1 and keys[i] != x:
        i = (i + 1) % 64
        keys[i] = 3
    if keys[i] == -1:
        keys[i] = x
    return i
`;
not.or_asked=once('    while keys[i] != -1 or go == 1:\n        i = (i + 1) % 64\n','x: int[4..999], go: int[0..1]');not.no_seven=T.once.replace('    return i','    while keys[i] != 7:\n        i = (i + 1) % 64\n    return i');
for(const [k,s] of Object.entries(T)){if(k==='once'){const c=R.check(s,{machine:false});ok(c.ok,k,c.message);for(const x of [4,63,64,999])run(k,s,[x],(x+1)%64);continue}const c=R.check(s,{machine:false});ok(c.ok,k,c.message);const f=C.study(s,{budget:60,beyond:false}).functions.at(-1);ok(f.both.time.limit!=null&&Number(f.both.time.limit)<200000,k,'time',f.both.time.limit);
 for(const xs of [i=>i,i=>64*i%1000,i=>7,i=>999-i,i=>(i*i*37)%1000]){const n=Number(/xs: int\[0..999\]\[=(\d+)\]/.exec(s)[1]),a=Array.from({length:n},(_,i)=>xs(i)),M={},r=V.execute(built(s),[a.map(BigInt)],{meter:M});ok(r.ok,k,r.code);ok(M.steps<=Number(f.both.time.limit),k,'steps',M.steps,f.both.time.limit);
  const d=new Set(a).size;if(k!=='with_break')ok(Number(r.value)===(k==='down'?n-d:d),k,r.value,d)}}
changed(T,not);for(const [k,s] of Object.entries(not))fails(k,s,['Unbounded']);
ok(H.decide(T.while_two).halts[0].why.some(x=>/goes round the 64 places of keys/.test(x)),'why it ends');for(const k of ['with_break','down']){const h=H.decide(T[k]);ok(h.verdict==='halts'&&h.keyword==='halt',k,h.verdict)}
// A search with a stack: every place is marked before it goes on the stack, so there is room, and the search ends.
const D={},un={};
D.islands=`halt def main(g: int[0..1][=6][=6]) -> int:
    var seen: bool[=36] = false
    list st: int[0..35][36] = []
    var n = 0
    for s in range(36):
        if g[s / 6][s % 6] == 1 and not seen[s]:
            n += 1
            seen[s] = true
            append(st, s)
            while len(st) > 0:
                let u = pop(st)
                let r = u / 6
                let c = u % 6
                if r > 0 and g[r - 1][c] == 1 and not seen[u - 6]:
                    seen[u - 6] = true
                    append(st, u - 6)
                if r < 5 and g[r + 1][c] == 1 and not seen[u + 6]:
                    seen[u + 6] = true
                    append(st, u + 6)
                if c > 0 and g[r][c - 1] == 1 and not seen[u - 1]:
                    seen[u - 1] = true
                    append(st, u - 1)
                if c < 5 and g[r][c + 1] == 1 and not seen[u + 1]:
                    seen[u + 1] = true
                    append(st, u + 1)
    return n
`;
D.lines=`halt def main(g: int[0..1][=36]) -> int:
    var seen: bool[=36] = false
    list st: int[0..35][36] = []
    var n = 0
    for s in range(36):
        if g[s] == 1 and not seen[s]:
            n += 1
            seen[s] = true
            append(st, s)
            while len(st) > 0:
                let u = pop(st)
                if u >= 6 and g[u - 6] == 1 and not seen[u - 6]:
                    seen[u - 6] = true
                    append(st, u - 6)
                if u < 30 and g[u + 6] == 1 and not seen[u + 6]:
                    seen[u + 6] = true
                    append(st, u + 6)
    return n
`;
D.graph=`halt def main(g: int[0..1][=36], s: int[0..35]) -> int:
    var seen: bool[=36] = false
    list st: int[0..35][36] = [s]
    seen[s] = true
    while len(st) > 0:
        let u = pop(st)
        for v in range(36):
            if g[v] == 1 and not seen[v]:
                seen[v] = true
                append(st, v)
    return 0
`;
un.no_mark=D.lines.replace('                    seen[u - 6] = true\n','');un.no_look=D.lines.replace(' and not seen[u - 6]','');un.wrong_mark=D.lines.replace('seen[u + 6] = true','seen[u] = true');un.twice=D.lines.replace('append(st, u + 6)','append(st, u + 6)\n                    append(st, u)');
// One is taken off before others go on, so 35 places do. 34 do not, if the first has a road to all others.
D.one_less=D.graph.replace('[36] = [s]','[35] = [s]');un.small=D.graph.replace('[36] = [s]','[34] = [s]');un.unmark=D.lines.replace('                let u = pop(st)\n','                let u = pop(st)\n                seen[u] = false\n');un.no_pop=D.graph.replace('pop(st)','st[-1]');un.late=D.graph.replace('                seen[v] = true\n','').replace('        for v','        seen[u] = true\n        for v');
for(const [k,s] of Object.entries(D)){const c=R.check(s,{machine:false});ok(c.ok,k,c.message);const f=C.study(s,{budget:60,beyond:false}).functions.at(-1);ok(f.both.time.limit!=null,k,'time')}
changed(D,un);for(const [k,s] of Object.entries(un))fails(k,s,['Unbounded','Capacity']);
// The stack and the marks do not pay for this one, since it puts back what it took. The clock ends it, after many more trips.
{const s='halt def main(s: int[0..4]) -> int:\n    var seen: bool[=5] = false\n    list st: int[0..4][5] = [s]\n    seen[s] = true\n    var t = 0\n    while len(st) > 0 and t < 1000:\n        t += 1\n        let u = pop(st)\n        if not seen[0]:\n            seen[0] = true\n            append(st, 0)\n        else:\n            append(st, u)\n    return t\n';
 const f=C.study(s,{budget:60,beyond:false}).functions.at(-1);for(const x of [0n,3n]){const M={},r=V.execute(built(s),[x],{meter:M});ok(r.ok&&r.value===1000n&&M.steps<=Number(f.both.time.limit),'the clock',M.steps,f.both.time.limit)}}
for(const [k,s] of Object.entries({even_step:not.even_step,late:un.late}))ok(H.decide(s.replace('halt def','def')).verdict!=='halts',k,'is said to halt');
let seed=11;const rnd=n=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)%n};
for(let t=0;t<20;t++){const g=Array.from({length:36},()=>t<2?1-t:rnd(3)?1:0),count=near=>{const seen=new Set();let n=0;for(let s=0;s<36;s++)if(g[s]&&!seen.has(s)){n++;const st=[s];seen.add(s);while(st.length)for(const v of near(st.pop()))if(g[v]&&!seen.has(v)){seen.add(v);st.push(v)}}return n};
 const up=u=>[u-6,u+6].filter(v=>v>=0&&v<36);run('islands',D.islands,[g],count(u=>[...up(u),...u%6?[u-1]:[],...u%6<5?[u+1]:[]]));run('lines',D.lines,[g],count(up));run('graph',D.graph,[g,rnd(36)],0);run('one_less',D.one_less,[g,rnd(36)],0)}
// A cache: the place that was found stays below the length of the list.
const cache=`halt def main(xs: int[0..9][=30]) -> int:
    list cache: int[4] = []
    var miss = 0
    for x in xs:
        var at = -1
        for i in range(len(cache)):
            if cache[i] == x:
                at = i
        if at < 0:
            miss += 1
            if len(cache) == 4:
                for i in range(3):
                    cache[i] = cache[i + 1]
                pop(cache)
            append(cache, x)
        else:
            for i in range(at, len(cache) - 1):
                cache[i] = cache[i + 1]
            cache[len(cache) - 1] = x
    return miss
`;
ok(R.check(cache).ok,'cache',R.check(cache).message);fails('cache, one too far',cache.replace('cache[len(cache) - 1] = x','cache[len(cache)] = x'),['OutOfBounds']);fails('cache, not found',cache.replace('var at = -1','var at = 0'),['OutOfBounds']);fails('cache, no room',cache.replace('                pop(cache)\n',''),['Capacity']);
for(let t=0;t<20;t++){const xs=Array.from({length:30},()=>rnd(t%10+1)),c=[];let miss=0;for(const x of xs){const i=c.indexOf(x);if(i<0){miss++;if(c.length===4)c.shift()}else c.splice(i,1);c.push(x)}run('cache',cache,[xs],miss)}
// One room for the caller, another for the function itself: k elements and not n.
const comb=`def comb(n: int[0..8], k: int[0..4], path: int[4], out: int[=1]):
    if k == 0:
        out[0] += 1
        return
    if n < k:
        return
    append(path, n)
    comb(n - 1, k - 1, path, out)
    pop(path)
    comb(n - 1, k, path, out)
def main() -> int:
    list path: int[4] = []
    var out: int[=1] = 0
    comb(8, 4, path, out)
    return out[0]
`;
ok(R.check(comb).ok,'comb',R.check(comb).message);run('comb',comb,[],70);fails('comb, one less',comb.replace(/path: int\[4\]/g,'path: int[3]'),['Capacity']);
console.log('PASS '+checks+' checks of lists that grow with a power, hash tables, searches with a stack and a cache.');
