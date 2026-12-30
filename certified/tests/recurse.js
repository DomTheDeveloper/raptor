// Functions that call themselves and change what their caller gave them: lists that grow and shrink, and marks of what was seen.
const path=require('path'),at_=process.argv.indexOf('--src'),src=(at_<0?path.join(__dirname,'../src'):path.resolve(process.argv[at_+1]))+'/',R=require(src+'engine.js'),V=require(src+'vm.js'),C=require(src+'cost.js'),H=require(src+'halt.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
const run=(s,args)=>{const r=V.execute(R.compile(s),args.map(function b(x){return Array.isArray(x)?x.map(b):BigInt(x)}));return r.ok?String(r.value):r.code};
const sure=s=>s.replace(/^def/gm,'halt def');
const yes=(name,s,...runs)=>{const c=R.check(s);ok(c.ok,name,c.code,c.line,c.message);for(const [args,want] of runs){const got=run(s,args);ok(got===String(want),name,JSON.stringify(args),'gives',got,'not',want)}};
const halts=(name,s,...runs)=>{yes(name,s,...runs);const c=R.check(sure(s));ok(c.ok,name,'as halt def',c.code,c.line,c.message);const d=H.decide(s);ok(d.verdict==='halts',name,d.verdict)};
const partial=s=>s.replace(/^def /gm,'mayhalt def ');
const open=(name,s)=>{
 const c=R.check(partial(s));
 ok(c.ok&&c.mode==='mayhalt',name,c.code,c.line,c.message);
 for(const total of [s,sure(s)]){
  const d=R.check(total);
  ok(!d.ok&&d.code==='Unbounded',name,'may not claim that it halts',d.code);
 }
};
const no=(name,s,code,line)=>{const c=R.check(s);ok(!c.ok&&c.code===code&&(!line||c.line===line),name,'gives',c.code,c.line,c.message)};
// No real run takes more steps or memory than was proved, and the limit is not above most.
const cost=(name,s,most)=>{const r=C.study(s,{budget:300,beyond:false});ok(r.ok,name);for(const f of r.functions){
  if(typeof most[f.name]==='number')ok(f.both.time.limit!=null&&Number(f.both.time.limit)<=most[f.name],name,f.name,'takes at most',f.both.time.limit);if(typeof most[f.name]==='string')ok((f.both.time.exact?'\u0398':'O')+f.time.slice(1)===most[f.name]||f.time===most[f.name],name,f.name,f.time);
  for(const p of f.points||[])ok(p.steps<=p.limit&&p.words<=p.room,name,f.name,JSON.stringify(p.args.map(String)),p.steps,p.limit,p.words,p.room)}};
const fold=n=>`    var t = 0\n    for x in ${n}:\n        t = (t * 31 + x + 500) % 1000003\n    return t\n`,want=xs=>xs.reduce((t,x)=>(t*31+x+500)%1000003,0);

// ---- Lists.
const tree='def walk(left: int[20], right: int[20], v: int, out: int[100]):\n    if v < 0 or v >= len(left) or v >= len(right) or len(out) >= 100:\n        return\n    append(out, v)\n    walk(left, right, left[v], out)\n    walk(left, right, right[v], out)\ndef main(left: int[20], right: int[20]) -> int:\n    list out: int[100] = []\n    walk(left, right, 0, out)\n'+fold('out');
yes('a walk over a tree',tree,[[[1,-1,3,-1],[2,-1,-1,-1]],want([0,1,2,3])],[[[],[]],0],[[[0],[0]],want(Array(100).fill(0))]);
const hanoi='def hanoi(n: int, a: int, b: int, c: int, moves: int[2000]):\n    if n <= 0:\n        return\n    hanoi(n - 1, a, c, b, moves)\n    if len(moves) < 2000:\n        append(moves, a * 10 + c)\n    hanoi(n - 1, b, a, c, moves)\ndef main(n: int[0..10]) -> int:\n    list moves: int[2000] = []\n    hanoi(n, 1, 2, 3, moves)\n    return len(moves) * 100 + (moves[0] if len(moves) > 0 else 0)\n';
halts('the towers of Hanoi',hanoi,[[0],0],[[1],113],[[2],312],[[10],102312]);cost('the towers of Hanoi',hanoi,{hanoi:'\u0398(2^n)'});
const subsets='def go(xs: int[10], i: int, path: int[10], goal: int) -> int:\n    if i >= len(xs) or i < 0 or len(path) >= 10:\n        return 1 if sum(path) == goal else 0\n    var n = go(xs, i + 1, path, goal)\n    append(path, xs[i])\n    n += go(xs, i + 1, path, goal)\n    pop(path)\n    return n\ndef main(xs: int[10], goal: int) -> int:\n    list path: int[10] = []\n    return go(xs, 0, path, goal)\n';
halts('subsets, with a pop after each call',subsets,[[[1,2,3,4],5],2],[[[1,2,3,4],0],1],[[[5,5,5],10],3],[[[],0],1]);cost('subsets',subsets,{main:'O(2^len(xs) * len(xs) / log len(xs))'});
const perms='def perms(xs: int[6], used: bool[=6], path: int[6], out: int[5000]):\n    if len(path) >= len(xs):\n        for x in path:\n            if len(out) < 5000:\n                append(out, x)\n        return\n    for i in range(len(xs)):\n        if not used[i]:\n            used[i] = true\n            append(path, xs[i])\n            perms(xs, used, path, out)\n            pop(path)\n            used[i] = false\ndef main(xs: int[6]) -> int:\n    var used: bool[=6] = false\n    list path: int[6] = []\n    list out: int[5000] = []\n    perms(xs, used, path, out)\n    return len(out) * 1000000 + (out[len(out) - 1] * 100 + out[0] if len(out) > 0 else 0)\n';
halts('permutations',perms,[[[1,2,3]],18000101],[[[1,2,3,4]],96000101],[[[]],0],[[[7]],1000707]);cost('permutations',perms,{perms:1e8});
const queens='def queens(n: int, row: int, cols: int[8], out: int[=1]):\n    if row >= n:\n        out[0] += 1\n        return\n    for c in range(n):\n        var ok = true\n        for r in range(len(cols)):\n            let d = cols[r] - c\n            if d == 0 or d == row - r or d == r - row:\n                ok = false\n        if ok and len(cols) < 8:\n            append(cols, c)\n            queens(n, row + 1, cols, out)\n            pop(cols)\ndef main(n: int[1..6]) -> int:\n    list cols: int[8] = []\n    var out: int[=1] = 0\n    queens(n, 0, cols, out)\n    return out[0]\n';
halts('queens',queens,[[1],1],[[2],0],[[3],0],[[4],2],[[5],10],[[6],4]);
const drain='def drain(q: int[50], into: int[50]) -> bool:\n    if len(q) == 0:\n        return true\n    if len(into) >= 50:\n        return false\n    append(into, pop(q))\n    return drain(q, into)\ndef main(xs: int[50]) -> int:\n    list q: int[50] = xs\n    list r: int[50] = [7]\n    let ok = drain(q, r)\n    return (1 if ok else 0) * 1000 + len(r) * 10 + len(q)\n';
halts('one list empties into another',drain,[[[1,2,3]],1040],[[[]],1010],[[Array(50).fill(1)],501]);cost('one list empties into another',drain,{drain:'O(len(q))',main:'\u0398(len(xs))'});
const turns=drain.replace('return drain(q, into)','return drain(into, q)');yes('the lists change places at each call',partial(turns),[[[]],1010]);open('the lists change places at each call',turns);
const both='def even(n: int, q: int[30]):\n    if n <= 0:\n        return\n    if len(q) < 30:\n        append(q, n * 2)\n    odd(n - 1, q)\ndef odd(n: int, q: int[30]):\n    if n <= 0:\n        return\n    if len(q) < 30:\n        append(q, n * 2 + 1)\n    even(n - 1, q)\ndef main(n: int[0..100]) -> int:\n    list q: int[30] = []\n    even(n, q)\n    odd(n, q)\n'+fold('q');
halts('two functions that call each other',both,[[0],0],[[3],want([6,5,2,7,4,3])]);
const rooms='def fill(q: int[10], n: int) -> int:\n    if n <= 0 or len(q) >= 10:\n        return n\n    append(q, n)\n    return fill(q, n - 1)\ndef twice(q: int[10], n: int) -> int:\n    return fill(q, n) + fill(q, n)\ndef main(n: int[0..20]) -> int:\n    list a: int[10] = []\n    list b: int[20] = [1]\n    list c = [5]\n    let x = twice(a, n)\n    let y = fill(b, n)\n    let z = fill(c, 3)\n    return ((x * 100 + y) * 100 + len(a) * 10 + len(b)) * 100 + len(c)\n';
halts('lists with different room',rooms,[[4],8504],[[0],104],[[12],14041004]);
const own='def f(q: int[9], n: int) -> int:\n    if n <= 0:\n        return len(q)\n    if len(q) < 9:\n        append(q, n)\n    let a = f(q, n - 1)\n    return a * 10 + len(q)\n';
halts('its value and the length',own+'def main(n: int) -> int:\n    list q: int[9] = [4]\n    let r = f(q, n)\n    return r * 10 + len(q)\n',[[0],11],[[2],3333],[[-3],11]);
yes('nothing calls it',own+'def main(n: int) -> int:\n    return n\n',[[4],4]);
yes('a list of bools',"def f(q: bool[9], n: int):\n    if n <= 0 or len(q) >= 9:\n        return\n    append(q, n % 2 == 0)\n    f(q, n - 1)\ndef main(n: int) -> int:\n    list q: bool[9] = []\n    f(q, n)\n    return count(q, true) if false else len(q) * 10 + (1 if len(q) > 0 and q[0] else 0)\n".replace('count(q, true) if false else ',''),[[4],41],[[3],30]);
// 1,023 moves have room in 2,000 places, and 2,047 do not.
const plain_moves=hanoi.replace('    if len(moves) < 2000:\n        append(moves, a * 10 + c)\n','    append(moves, a * 10 + c)\n');halts("room for every move",plain_moves,[[0],0],[[2],312],[[10],102312]);no("a full list",plain_moves.replace('int[0..10]','int[0..11]'),'Capacity',9);
no('an empty list',drain.replace('    if len(q) == 0:\n        return true\n',''),'Empty',4);
no('a place behind the end','def f(q: int[9], n: int) -> int:\n    if n <= 0:\n        return q[2]\n    return f(q, n - 1)\ndef main(n: int) -> int:\n    list q: int[9] = []\n    clear(q)\n    return f(q, n)\n'.replace('    if n <= 0','    if n > 100:\n        clear(q)\n    if n <= 0'),'OutOfBounds',5);
no('a pop after a call that may have emptied it','def f(q: int[9], n: int):\n    if n <= 0:\n        clear(q)\n        return\n    append(q, n) if false else f(q, n - 1)\n'.replace('append(q, n) if false else f','f')+'    pop(q)\ndef main(n: int) -> int:\n    list q: int[9] = [1]\n    f(q, n)\n    return len(q)\n','Empty',6);
no('the same list twice',drain.replace('return drain(q, into)','return drain(q, q)'),'Shared',7);
no('a result that is an array','def f(q: int[9], n: int) -> int[9]:\n    if n > 0 and len(q) < 9:\n        append(q, n)\n        return f(q, n - 1)\n    return [n]\ndef main(n: int) -> int:\n    list q: int[9] = []\n    return len(f(q, n))\n','Unsupported',1);
no('a list that a loop goes through','def f(q: int[9], n: int):\n    for x in q:\n        if n > 0 and len(q) < 9:\n            append(q, n)\n            f(q, n - 1)\ndef main(n: int) -> int:\n    list q: int[9] = [1]\n    f(q, n)\n    return len(q)\n','Immutable');
{const c=R.check('def f(q: int[9], n: int):\n    append(q, n)\n    if n > 0:\n        f(q, n - 1)\ndef main(n: int) -> int:\n    list q: int[9] = []\n    f(q, n)\n    return 0\n');ok(c.code==='Capacity'&&/len\(q\) >= 9/.test(c.message)&&!/\$/.test(c.message),'the message speaks of the length',c.message)}
{const c=R.check('def f(q: int[9], n: int) -> int:\n    if n <= 0:\n        return 0\n    pop(q)\n    return f(q, n - 1)\ndef main(n: int) -> int:\n    list q: int[9] = []\n    return f(q, n)\n');ok(c.code==='Empty'&&!/\$|0, 0/.test(c.message)&&/f\(\[/.test(c.message),'an example with the elements that the list has',c.message)}

// A function that changes a list can say that it halts, also where its body takes the place of the call.
const push='def fill(q: int[9], n: int):\n    var i = n\n    while i > 0:\n        append(q, i)\n        i -= 4\ndef main(n: int[0..20]) -> int:\n    list q: int[9] = []\n    fill(q, n)\n    return len(q)\n';
halts('a claim about a function that appends',push,[[20],5]);
const spin=push.replace('        append(q, i)\n','        if len(q) < 9:\n            append(q, i)\n');
no('a false claim about a function that appends',sure(spin).replace('i -= 4','i += 4'),'Unbounded');no('a false claim, and the caller says nothing',spin.replace('def fill','halt def fill').replace('i -= 4','i = i'),'Unbounded');
yes('it never halts, and nobody calls it now',spin.replace('def fill','nohalt def fill').replace('while i > 0','while true').replace('    fill(q, n)\n',''),[[3],0]);

// An error stays in the call that made it, also in one of many open calls.
const deep='def f(n: int) -> Result[int]:\n    if n <= 0:\n        return error(EmptyError)\n    var a = 5\n    match f(n - 1):\n        ok(v):\n            a = v\n        err(_):\n            a = 5\n    if a > 6:\n        return error(EmptyError)\n    let b = f(n - 2)?\n    return a + b\ndef main(n: int) -> int:\n    match f(n):\n        ok(v):\n            return v\n        err(_):\n            return 0\n';
{const f=n=>{if(n<=0)return null;const a=f(n-1)??5;if(a>6)return null;const b=f(n-2);return b===null?null:a+b};yes('errors between open calls',deep,...[0,1,2,3,4,5,9].map(n=>[[n],f(n)??0]));}
// More than 200 open calls run in another way.
yes('an error far down is handled one call above','def f(n: int[0..900], d: int[0..3]) -> Result[int]:\n    if n == 0:\n        let q = (10 / d)?\n        return q\n    match f(n - 1, d):\n        ok(x):\n            return x + 1\n        err(_):\n            return 5\ndef main(n: int[0..900], d: int[0..3]) -> int:\n    match f(n, d):\n        ok(x):\n            return x\n        err(_):\n            return 100\n',[[600,0],604],[[600,2],605],[[0,0],100],[[9,0],13]);

// ---- Marks. Each run marks an element that had no mark, so the calls run out.
const search=(how,mark='true',test='not seen[v]',no_='')=>`def dfs(e: int[0..1][=6][=6], u: int[0..5], seen: ${how}[=6], order: int[6]):\n${no_}    seen[u] = ${mark}\n    if len(order) < 6:\n        append(order, u)\n    for v in range(6):\n        if e[u][v] == 1${test?' and '+test:''}:\n            dfs(e, v, seen, order)\ndef main(e: int[0..1][=6][=6]) -> int:\n    var seen: ${how}[=6] = ${how==='bool'?'false':how==='int'?'0':'-1'}\n    list order: int[6] = []\n    dfs(e, 0, seen, order)\n`+fold('order');
const g=(...es)=>{const a=Array(36).fill(0);for(const [u,v] of es)a[u*6+v]=1;return a},some=[[[g([0,2],[2,1],[1,0],[2,4])],want([0,2,1,4])],[[g()],want([0])],[[Array(36).fill(1)],want([0,1,2,3,4,5])]];
const after=search('bool','true','','    if seen[u]:\n        return\n');
halts('a search that looks before it calls',search('bool'),...some);halts('a search that looks after the call',after,...some);
halts('marks that are numbers',search('int','u + 1','seen[v] == 0'),...some);halts('marks below zero',search('int[-1..9]','u','seen[v] < 0').replace('= -1','= -1'),...some);
cost('a search that looks before it calls',search('bool'),{dfs:700,main:900});cost('a search that looks after the call',after,{dfs:900,main:1100});
const flood='def fill(g: int[=6][=6], r: int, c: int, color: int[1..9]):\n    if r < 0 or r >= 6 or c < 0 or c >= 6:\n        return\n    if g[r][c] != 0:\n        return\n    g[r][c] = color\n    fill(g, r + 1, c, color)\n    fill(g, r - 1, c, color)\n    fill(g, r, c + 1, color)\n    fill(g, r, c - 1, color)\ndef main(g: int[=6][=6]) -> int:\n    var h = g\n    fill(h, 0, 0, 5)\n    return sum(h)\n';
halts('flood fill',flood,[[Array(36).fill(0)],180],[[Array(36).fill(1)],36],[[Array.from({length:36},(_,i)=>i>=6&&i<12?1:0)],36]);cost('flood fill',flood,{fill:4000,main:4500});
const lone='def main(e: int[0..1][=6][=6]) -> int:\n    var seen: bool[=6] = false\n    dfs(e, 0, seen)\n    return 1 if seen[5] else 0\n',bare=body=>'def dfs(e: int[0..1][=6][=6], u: int[0..5], seen: bool[=6]):\n'+body+lone,loop='    for v in range(6):\n        if e[u][v] == 1:\n            dfs(e, v, seen)\n',look='    if seen[u]:\n        return\n';
halts('only marks',bare(look+'    seen[u] = true\n'+loop),[[g([0,3],[3,5],[5,0])],1],[[g([0,3])],0]);
open('no mark',bare(look+loop));open('the mark comes too late',bare(look+loop+'    seen[u] = true\n'));open('another element is marked',bare(look+'    seen[0] = true\n'+loop));
open('the mark goes away before the calls',bare(look+'    seen[u] = true\n    seen[u] = false\n'+loop));open('one mark goes away for each new one',bare(look+'    seen[u] = true\n    seen[(u + 1) % 6] = false\n'+loop));
open('nobody looks',bare('    seen[u] = true\n'+loop));open('it looks at another element',bare(look+'    seen[u] = true\n'+loop.replace('== 1:','== 1 and not seen[u]:')).replace(look,''));
// A mark that goes away after the calls: each path is still short, but there may be many of them.
{const s=bare(look+'    seen[u] = true\n'+loop+'    seen[u] = false\n');halts('the mark goes away after the calls',s,[[g([0,5],[5,0])],0]);const f=C.study(s,{budget:300}).functions[0],full=run(s,[Array(36).fill(1)]);ok(full==='0'&&(f.both.time.limit==null||f.both.time.limit>20000n),'all paths are counted',f.both.time.limit);cost('all paths',s,{})}
// The first run may find a mark, and the marks come too late for the calls. The checker once asked itself about this without end.
open('marks after the calls, and a look before them',bare(look+'    for v in range(6):\n        if e[u][v] == 1 and not seen[v]:\n            dfs(e, v, seen)\n    seen[u] = true\n    seen[0] = true\n'));
// The walk between the calls takes a mark away: then the marks do not pay for all runs.
open('another function clears the marks','def wipe(seen: bool[=6]):\n    for i in range(6):\n        seen[i] = false\n'+bare(look+'    seen[u] = true\n'+loop.replace('            dfs','            wipe(seen)\n            dfs')));
// All marks go away at the end of a run. Then the next call finds as many free elements as this one did, and it never ends.
const six='def main(n: int) -> int:\n    var seen: bool[=6] = false\n    f(seen, 0)\n    return 1\n',marks_='def f(seen: bool[=6], u: int[0..5]):\n    if seen[u]:\n        return\n    seen[u] = true\n',all_='    for v in range(6):\n        f(seen, v)\n';
open('all marks go away at the end',marks_+all_+'    for i in range(6):\n        seen[i] = false\n'+six);
// One call looks at the mark before, and another one does not.
const free=marks_.replace('    if seen[u]:\n        return\n','');
open('only one of two calls looks',free+'    let a = (u + 1) % 6\n    if not seen[a]:\n        f(seen, a)\n    f(seen, (u + 2) % 6)\n'+six);
open('a call that looks, and one that does not',free+all_.replace('        f','        if not seen[v]:\n            f')+'    f(seen, u)\n'+six);
// Each run marks two elements, and gives one back between its calls. So there can be more runs than elements.
{const s='def f(seen: bool[=12], u: int[0..11]):\n    if u >= 11:\n        return\n    if seen[u] or seen[u + 1]:\n        return\n    seen[u] = true\n    seen[u + 1] = true\n    f(seen, u)\n    let a = (u + 1) % 12\n    if seen[a]:\n        seen[a] = false\n    f(seen, (u + 1) % 12)\n'+six.replace('=6','=12');
 halts('a mark comes back between the calls',s);ok(Number(C.study(s,{budget:20,beyond:false}).functions[0].both.time.limit)>100000,'marks that come back do not pay')}
// f calls itself last, so its a gets another name. The a in what g requires is the one of g.
{const s=`def g(a: int[-20..20], b: int) -> int[0..60]:
    require a <= b
    var v0: int = (a - b)
    var v1: int = (2 + b)
    if a != 0:
        return max(0, (100 / a) % 61)
    if v0 > -1:
        if b != 0:
            return max(0, (100 / b) % 61)
        if a % 2 == 0:
            return max(0, (v1 - (a / 3)) % 61)
        return max(0, ((v0 / 7) % 7) % 61)
    return max(0, (a - b) % 61)

def f(a: int) -> int:
    ensure result >= 0
    if a == a:
        if a % 2 != 0:
            return max(0, g((7 % 21), ((7 % 21) + 2)) % 61)
        return max(0, ((100 / (g((a % 21), ((a % 21) + 2)) + 1)) - (3 - a)) % 61)
    return f((a - 2))
`,f=R.compile(s);for(const [a,want] of [[6,8],[-16,20]]){const r=V.execute(f,[BigInt(a)],{});ok(r.ok&&r.value===BigInt(want),'what g requires',a,r.code||r.value)}}
console.log('PASS '+checks+' checks of recursive functions that change lists and marks.');
