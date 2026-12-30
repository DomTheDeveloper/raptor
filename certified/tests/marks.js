// Lists of what a program has marked: each element that passes a test passes it once, because the branch then changes it.
// Accepted programs run against JavaScript, and every one of the programs with a fault stays refused.
const path=require('path'),cp=require('child_process'),at=process.argv.indexOf('--src');
const SRC=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),R=require(SRC+'/engine.js'),V=require(SRC+'/vm.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
const big=x=>Array.isArray(x)?x.map(big):BigInt(x);
const yes=(name,src,runs,want)=>{
 const c=R.check(src);ok(c.ok,name,'is accepted, not',c.code,c.line,c.message);const fns=R.compile(src);
 for(const a of runs){const r=V.execute(fns,a.map(big)),w=want(...a);ok(r.ok&&String(r.value)===String(w),name,JSON.stringify(a),'gives',r.ok?r.value:r.code,'and not',w)}
};
const no=(name,src,code,line)=>{const c=R.check(src);ok(!c.ok&&c.code===code&&(!line||c.line===line),name,'is refused with',code,line||'','and not',c.ok?'accepted':c.code+' '+c.line+' '+c.message)};
let seed=7;const rnd=n=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)%n};
const graph=(n,p)=>Array.from({length:n*n},()=>+(rnd(10)<p)),graphs=[0,1,2,3,5,9,10].map(p=>graph(6,p)),every=graphs.flatMap(g=>[0,3,5].map(s=>[g,s]));
const walk=(e,s,n=6)=>{const d=Array(n).fill(-1),q=[s];d[s]=0;for(const u of q)for(let v=0;v<n;v++)if(e[u*n+v]&&d[v]<0){d[v]=d[u]+1;q.push(v)}return {d,q}};
const far=(e,s)=>{const {d,q}=walk(e,s);return q.length*100+Math.max(...d)};

// ---- Breadth first search, in many ways.
const head='def main(e: int[0..1][=6][=6], start: int[0..5]) -> int:\n';
const bfs=(o={})=>head+`    var dist: int[=6] = ${o.fill??'-1'}
    list queue: int[${o.room??6}] = [start]
${o.start??'    dist[start] = 0\n'}    var i = 0
    var far = 0
    while i < len(queue):
        let u = queue[i]
        i += 1
        far = max(far, dist[u])
        for v in range(6):
            if ${o.test??'e[u][v] == 1 and dist[v] < 0'}:
${o.body??'                dist[v] = dist[u] + 1\n                append(queue, v)\n'}    return len(queue) * 100 + far
`;
yes('breadth first',bfs(),every,far);
yes('the test the other way round',bfs({test:'0 > dist[v] and e[u][v] == 1'}),every,far);
yes('append before the mark',bfs({body:'                append(queue, v)\n                dist[v] = dist[u] + 1\n'}),every,far);
yes('equal to the first value',bfs({test:'e[u][v] == 1 and dist[v] == -1'}),every,far);
yes('two tests inside each other',bfs({test:'e[u][v] == 1',body:'                if dist[v] < 0:\n                    dist[v] = dist[u] + 1\n                    append(queue, v)\n'}),every,far);
yes('continue where the test fails',bfs({test:'e[u][v] == 0 or dist[v] >= 0',body:'                continue\n            dist[v] = dist[u] + 1\n            append(queue, v)\n'}),every,far);
yes('more room',bfs({room:9}),every,far);
no('the start is not marked',bfs({start:''}),'Capacity',13);
yes('the start is not marked, with room for one more',bfs({start:'',room:7}),[],()=>0);
no('no mark',bfs({body:'                append(queue, v)\n'}),'Capacity');
no('twice for each mark',bfs({body:'                dist[v] = dist[u] + 1\n                append(queue, v)\n                append(queue, v)\n'}),'Capacity');
no('another element is marked',bfs({body:'                dist[u] = dist[u] + 1\n                append(queue, v)\n'}),'Capacity');
no('the mark passes the test itself',bfs({body:'                dist[v] = dist[u] - 1\n                append(queue, v)\n'}),'Capacity');
no('the mark is undone',bfs({body:'                dist[v] = 0\n                append(queue, v)\n                dist[v] = -1\n'}),'Capacity');
no('another mark is undone',bfs({body:'                dist[v] = 0\n                append(queue, v)\n                dist[u] = -1\n'}),'Capacity');
no('all marks go away in each trip',bfs({body:'                dist[v] = 0\n                append(queue, v)\n            if u == 5 and v == 5:\n                dist[0] = -1\n'}),'Capacity');
no('one place too few',bfs({room:5}),'Capacity');
no('a test that marked elements pass',bfs({test:'e[u][v] == 1 and dist[v] < 1'}),'Capacity');
no('a test that no longer matters',bfs({test:'e[u][v] == 1 or dist[v] < 0'}),'Capacity');
no('append after the test of a new element',bfs({test:'dist[v] < 0',body:'                dist[v] = 0\n            append(queue, v)\n'}),'Capacity');
// ---- The lower limit of the elements is itself proved.
no('the first mark lies below the first value',bfs({start:'    dist[start] = -5\n',body:'                dist[v] = dist[u] + 1\n                append(queue, v)\n'}),'Capacity');
no('an element goes below the first value later',bfs({body:'                dist[v] = dist[u] + 1\n                append(queue, v)\n                if u == 3:\n                    dist[u] = -3\n'}),'Capacity');
// ---- A call changes the marks.
const wipe=(b,c)=>`def wipe(a: int[=6], i: int[0..5]):\n    a[i] = ${b}\n`+bfs({body:`                dist[v] = dist[u] + 1\n                append(queue, v)\n                wipe(dist, ${c})\n`});
no('a call takes the mark away',wipe('-1','v'),'Capacity');no('a call takes another mark away',wipe('-1','u'),'Capacity');
no('a call between the test and the mark',"def back(a: int[=6], i: int[0..5]) -> int:\n    a[i] = -1\n    return 1\n"+bfs({body:'                dist[v] = back(dist, u)\n                append(queue, v)\n'}),'Capacity');
yes('a call that only reads',"def look(a: int[=6], i: int[0..5]) -> int:\n    return a[i]\n"+bfs({body:'                dist[v] = dist[u] + 1\n                far += look(dist, u) * 0\n                append(queue, v)\n'}),every,far);
// A place that was read keeps its value only until something changes.
no('a value that was read before a change',head+'    var a: int[=6] = 1\n    let x = a[start]\n    a[e[0][0]] = 0\n    if a[start] == 1 and x == 1:\n        a[start] = 2\n        a[start] += 0\n    let y: int[1..2] = a[start]\n    return y + x\n','Range',8);
const again=(b,h='')=>h+head+`    var a: int[=6] = 1\n    var n = 0\n    let k = e[0][0]\n    if a[3] == 1:\n        a[3] = 2\n        n += 1\n    let x = a[k]\n${b}    return n + x\n`,set='def set(a: int[=6], i: int[0..5]):\n    a[i] = 5\n';
yes('the same element twice',again('    assert a[k] == x\n'),every,()=>2);
no('after another element changed',again('    a[start] = 5\n    assert a[k] == x\n'),'Assertion');
no('after a call',again('    set(a, start)\n    assert a[k] == x\n',set),'Assertion');
no('in the next trip',again('    for i in range(3):\n        assert a[k] == x\n        a[start] = 5\n'),'Assertion');
const later=b=>head+`    var a: int[=6] = 1\n    a[4] = 2\n    var n = 0\n    let k = e[0][0]\n    let x = a[k]\n    for i in range(3):\n        assert a[k] == x\n${b}    if a[3] == 1:\n        a[3] = 2\n        n += 1\n    return n + x\n`;
yes('in a loop that changes nothing',later(''),every,()=>2);no('in a loop that changes it for the next trip',later('        a[start] = 5\n'),'Assertion');
no('after one of two ways',again('    if start > 2:\n        a[start - 3] = 5\n    assert a[k] == x\n'),'Assertion');
const zero='                dist[v] = 0\n                append(queue, v)\n';
yes('marks of one value',bfs({body:zero}),every,(e,s)=>walk(e,s).q.length*100);
no('a call puts something below the first value','def low(a: int[=6], i: int[0..5]):\n    a[i] = -5\n'+bfs({room:7,start:'    low(dist, start)\n'}),'Capacity');
for(const [t,fill,mark] of [['!= 1',0,1],['<= -1',-1,3],['>= 5',5,0],['> 4',7,4],['== 0',0,9]]){
 const o={fill,test:'e[u][v] == 1 and dist[v] '+t,start:`    dist[start] = ${mark}\n`,body:`                dist[v] = ${mark}\n                append(queue, v)\n`};
 yes('a test '+t,bfs(o),every,(e,s)=>walk(e,s).q.length*100+Math.max(0,mark));no('a mark that passes '+t,bfs({...o,body:o.body.replace('= '+mark,'= '+fill)}),'Capacity');
}
yes('four tests in one if',head+'    var t = 0\n    for u in range(6):\n        for v in range(6):\n            if u != start and e[u][v] == 1 and v > 1 and e[v][u] == 0:\n                t += u * 6 + v\n    return t\n',every,(e,s)=>{let t=0;for(let u=0;u<6;u++)for(let v=0;v<6;v++)if(u!==s&&e[u*6+v]===1&&v>1&&e[v*6+u]===0)t+=u*6+v;return t});
no('one more where a test fails',bfs().replace('    return len','    if dist[start] >= 0:\n        append(queue, 0)\n    return len'),'Capacity');
const made=fill=>head+`    var a: int[=6] = ${fill}\n    var n = 0\n    for v in range(6):\n        if a[v] == 0:\n            a[v] = 1\n            n += 1\n    if a[start] != 0:\n        return 10 / n\n    return 0\n`;
yes('a marked element was marked',made(0),every,()=>1);no('nothing passed the test from the start',made(1),'DivideByZero');
no('a test that fails is no proof of anything',head+'    var a: int[=6] = 1\n    var n = 0\n    if a[start] == 0:\n        a[start] = 1\n        n += 1\n    else:\n        return [1, 2][n + 5]\n    return n\n','OutOfBounds');
no('a call undoes marks of one value',"def wipe(a: int[=6], i: int[0..5]):\n    a[i] = -1\n"+bfs({body:zero+'                wipe(dist, u)\n'}),'Capacity');
// ---- A queue written by hand, and a stack.
const hand=(o={})=>head+`    var seen: bool[=6] = false
    var queue: int[0..5][=6] = 0
    var size = 1
    queue[0] = start
${o.start??'    seen[start] = true\n'}    var i = 0
    while i < size:
        let u = queue[i]
        i += 1
        for v in range(6):
            if e[u][v] == 1 and not seen[v]:
                seen[v] = ${o.mark??'true'}
                queue[size] = v
                size += 1
    return size
`;
yes('a queue of a fixed size',hand(),every,(e,s)=>walk(e,s).q.length);
no('its start is not marked',hand({start:''}),'OutOfBounds');no('its mark says nothing',hand({mark:'false'}),'OutOfBounds');
yes('depth first',head+'    var seen: bool[=6] = false\n    list todo: int[6] = [start]\n    seen[start] = true\n    var n = 0\n    while len(todo) > 0:\n        let u = pop(todo)\n        n += 1\n        for v in range(6):\n            if e[u][v] == 1 and not seen[v]:\n                seen[v] = true\n                append(todo, v)\n    return n\n',every,(e,s)=>walk(e,s).q.length);
no('a stack where only the taken ones are marked',head+'    var seen: bool[=6] = false\n    list todo: int[6] = [start]\n    var n = 0\n    while len(todo) > 0 and n < 99:\n        let u = pop(todo)\n        n += 1\n        seen[u] = true\n        for v in range(6):\n            if e[u][v] == 1 and not seen[v]:\n                append(todo, v)\n    return n\n','Capacity');
const topo=(o={})=>`def main(e: int[0..1][=6][=6]) -> int:
    var need: int[=6] = 0
    for u in range(6):
        for v in range(6):
            need[v] += e[u][v]
    var done: bool[=6] = false
    list order: int[0..5][6] = []
    for turn in range(6):
        for v in range(6):
            if not done[v] and need[v] == 0:
${o.mark??'                done[v] = true\n'}                append(order, v)
                for w in range(6):
                    need[w] -= e[v][w]
    return len(order)
`;
yes('topological order',topo(),[...graphs,Array.from({length:36},(_,k)=>+(k%6>Math.floor(k/6)))].map(g=>[g]),e=>{const gone=new Set();for(let more=true;more;){more=false;for(let v=0;v<6;v++)if(!gone.has(v)&&![0,1,2,3,4,5].some(u=>e[u*6+v]&&!gone.has(u))){gone.add(v);more=true}}return gone.size});
no('the same without the mark',topo({mark:''}),'Capacity');
const unique=n=>`def main(xs: int[0..9][50]) -> int:\n    var seen: bool[=10] = false\n    list out: int[0..9][${n}] = []\n    for x in xs:\n        if not seen[x]:\n            seen[x] = true\n            append(out, x)\n    var t = 0\n    for x in out:\n        t = t * 10 + x\n    return t\n`;
yes('each value once',unique(10),[[[]],[[3,3,3]],[[1,2,1,9,0,9]],[[9,8,7,6,5,4,3,2,1,0,1,2,3]]],xs=>Number([...new Set(xs)].join('')||0));
no('each value once, one place too few',unique(9),'Capacity');
// ---- What no run reaches can not go wrong.
const sleep=(t)=>`def main(xs: int[5], n: int[0..9]) -> int:\n    if ${t}:\n        return xs[n + 100] / (n - n)\n    return n\n`;
yes('statements that no run reaches',sleep('n > 9'),[[[],3]],(xs,n)=>n);no('statements that one input reaches',sleep('n > 8'),'OutOfBounds');
no('they still need a meaning',sleep('n > 9').replace('n + 100','m'),'Name');

// ---- sum, any, all, max and min of what a loop gives.
const five=[[[],0],[[1,2,3],2],[[-4,7,0,7],7],[[5,5,5,5,5],5]],m='def main(xs: int[5], n: int) -> int:\n';
yes('a sum',m+'    return sum(x * n for x in xs)\n',five,(xs,n)=>xs.reduce((t,x)=>t+x*n,0));
yes('a sum of some',m+'    return sum(x for x in xs if x != n) * 100 + sum(i for i in range(n))\n',five,(xs,n)=>xs.filter(x=>x!==n).reduce((t,x)=>t+x,0)*100+n*(n-1)/2);
yes('any',m+'    if any(x == n for x in xs):\n        return 1\n    return 0\n',five,(xs,n)=>+xs.includes(n));
yes('all',m+'    let t = all(x != n for x in xs)\n    return 1 if t and n != 2 else 0\n',five,(xs,n)=>+(!xs.includes(n)&&n!==2));
yes('any and all of some',m+'    return (1 if any(x > 0 for x in xs if x < n) else 0) + (2 if all(x > 0 for x in xs if x < n) else 0)\n',five,(xs,n)=>+xs.some(x=>x<n&&x>0)+2*+xs.every(x=>x>=n||x>0));
yes('places and elements',m+'    return sum(i * x for i, x in enumerate(xs))\n',five,xs=>xs.reduce((t,x,i)=>t+i*x,0));
yes('the largest',m+'    return max(x * x for x in range(1, 6)) + min(i - 3 for i in range(4))\n',five,()=>22);
yes('inside each other',m+'    return sum(sum(i * j for j in range(4)) for i in range(4))\n',five,()=>36);
no('the largest of maybe nothing',m+'    return max(x for x in xs)\n','OutOfBounds');
no('a sum of tests',m+'    return sum(x > 1 for x in xs)\n','TypeMismatch');no('any of numbers',m+'    return 1 if any(x for x in xs) else 0\n','TypeMismatch');
// ---- One element of an array that is written out, and a fixed array from a list.
yes('directions',m+'    var t = 0\n    for d in range(4):\n        t = t * 10 + [1, -1, 0, 2][d]\n    return t\n',five,()=>902);
yes('a choice',m+'    return [10, 20, 30][abs(n) % 3] + (1 if [true, false][abs(n) % 2] else 0)\n',five,(xs,n)=>[10,20,30][n%3]+ +(n%2===0));
no('outside of it',m+'    return [1, 2][n]\n','OutOfBounds');
yes('a table',m+'    var p: int[0..81][=10] = [i * i for i in range(10)]\n    p[3] = 0\n    return p[abs(n) % 10] + p[3]\n',five,(xs,n)=>n%10===3?0:(n%10)**2);
yes('a part of one size',m+'    let p = [i for i in range(10)]\n    let q: int[=3] = p[2:5]\n    return q[0] * 100 + q[2]\n',five,()=>204);
no('a table of another size',m+'    var p: int[=10] = [i for i in range(9)]\n    return p[0]\n','TypeMismatch',2);
no('a table that is too small',m+'    var p: int[=5] = [i for i in range(9)]\n    return p[0]\n','TypeMismatch',2);
no('a table of a size that the run decides',m+'    var p: int[=5] = [x for x in xs]\n    return p[0]\n','TypeMismatch',2);
// ---- A function changes rows and columns as a whole, and words that are names again.
yes('rows and columns from a call','def turn(a: int[=2][=3]) -> int[=2][=3]:\n    var b: int[=2][=3] = 0\n    for y in range(2):\n        for x in range(3):\n            b[y][x] = a[1 - y][2 - x] + 1\n    return b\ndef main(n: int) -> int:\n    var a: int[=2][=3] = 0\n    a[0][1] = n\n    for i in range(3):\n        a = turn(a)\n    return a[1][1] * 10 + a[0][0]\n',[[4],[0]],n=>(n+3)*10+3);
no('rows of another size','def f() -> int[=3][=2]:\n    var b: int[=3][=2] = 0\n    return b\ndef main(n: int) -> int:\n    var a: int[=2][=3] = 0\n    a = f()\n    return a[0][0]\n','TypeMismatch');
yes('stack, open, free and finite are names','def main(open: int, free: int) -> int:\n    list stack: int[10] = [open, free]\n    append(stack, 3)\n    var arena = pop(stack)\n    let finite = 1\n    return arena * 100 + finite + stack[0]\n',[[5,6]],a=>301+a);
{const c=R.check('def main(append: int) -> int:\n    return 1\n');ok(!c.ok&&/append is a word of the language/.test(c.message),'a word that is taken is named')}
{const c=R.check('def main(a: int[=99], n: int[0..99]) -> int:\n    return a[n]\n');ok(!c.ok&&c.message.length<260&&/and 93 more/.test(c.message),'a long array is cut',c.message)}
// ---- Random programs of this kind. What is accepted never fails.
// Node's heap setting on the parent does not propagate to a child.
const fuzz=path.join(__dirname,'../../stress/fuzz/marks.js');
for(const seed of [1,5]){
 const r=cp.spawnSync(process.execPath,['--max-old-space-size=400',fuzz,String(seed),'70','--src',SRC],{encoding:'utf8'});
 ok(r.status===0,'random programs, seed',seed,r.signal||r.error||r.status,(r.stdout+r.stderr).slice(0,600));
 const summary=JSON.parse(r.stdout.trim().split('\n').at(-1));
 ok(summary.accepted>0&&summary.bad===0,'empty or failing sample',seed,r.stdout);
 checks+=summary.accepted;
}
console.log('PASS '+checks+' checks of marks, loops inside an expression and unreachable statements.');
