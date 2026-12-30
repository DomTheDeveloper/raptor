// What the elements of an array add up to, and how many of them are left: counting sort, moves of money, weighted choice,
// the search for a free place, Dijkstra. 1 is accepted. 0 has a fault, and stays refused.
const path=require('path'),at=process.argv.indexOf('--src'),src=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]);
const R=require(src+'/engine.js'),V=require(src+'/vm.js'),C=require(src+'/cost.js');let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
const srt=(a='range(100)',cap=500,inner='range(count[v])',inc='1')=>`def main(xs: int[0..99][500]) -> int:
    var count: int[=100] = 0
    for x in xs:
        count[x] += ${inc}
    list out: int[0..99][${cap}] = []
    for v in ${a}:
        for i in ${inner}:
            append(out, v)
    return len(out)
`;
const gone=(from,step,say)=>`def main(xs: int[0..9][50]) -> int:
    var a: int[=10] = 0
    for x in xs:
        a[x] += 3
    var left = sum(a)
    var v = ${from}
    while v < 10:
        left -= a[v]
        ${step}
    assert ${say}
    return 0
`;
const P={
 'counting sort':[1,srt()],
 'one place short':[0,srt(undefined,499)],
 'counts twice':[0,srt(undefined,500,undefined,'2')],
 'counts twice with room':[1,srt(undefined,1000,undefined,'2')],
 'one more each':[0,srt(undefined,500,'range(count[v] + 1)')],
 'from 1':[1,srt('range(1, 100)')],
 'values themselves':[1,srt().replace('for v in range(100):','for c in count:').replace('range(count[v])','range(c)').replace('append(out, v)','append(out, 1)')],
 'every place twice':[0,srt().replace('for v in range(100):','for w in range(200):\n        let v = w % 100')],
 'the same place':[0,srt(undefined,500,'range(count[5])')],
 'put in between, after a loop that puts nothing':[0,srt().replace('            append(out, v)\n','            append(out, v)\n        if v < 99:\n            count[v + 1] += 1\n').replace('    list out','    var z = 0\n    for c in count:\n        z += c\n    list out')],
 'all are gone':[1,gone('0','v += 1','left == 0')],
 'the first is still there':[0,gone('1','v += 1','left == 0')],
 'at least 0, from 1':[1,gone('1','v += 1','left >= 0')],
 'it stops too soon':[0,gone('0','v += 1','left == 0').replace('while v < 10:','while v < 10 and v != len(xs):')],
 'it goes on by one twice':[0,gone('0','v += 1\n        if v < 9:\n            v += 1','left == 0')],
 'it starts again':[0,gone('0','if left > 90:\n            v = 0\n        else:\n            v += 1','left >= 0')],
 'put in between':[0,srt().replace('            append(out, v)\n','            append(out, v)\n        if v < 99:\n            count[v + 1] += 1\n')],
 'while':[1,srt().replace('    for v in range(100):\n        for i in range(count[v]):\n            append(out, v)\n','    var v = 0\n    while v < 100:\n        var i = 0\n        while i < count[v]:\n            append(out, v)\n            i += 1\n        v += 1\n')],
 'while that stays':[0,srt().replace('    for v in range(100):\n        for i in range(count[v]):\n            append(out, v)\n','    var v = 0\n    while v < 100:\n        var i = 0\n        while i < count[v]:\n            append(out, v)\n            i += 1\n        if i != 3:\n            v += 1\n')],
 'backwards':[1,srt().replace('    for v in range(100):\n        for','    for w in range(100):\n        let v = 99 - w\n        for')],
 'range down':[1,srt('range(99, -1, -1)')],
 'range down, short':[0,srt('range(99, -1, -1)',499)],
 'even places':[1,srt('range(0, 100, 2)')],
 'even places, short':[0,srt('range(0, 100, 2)',499)],
 'while down':[1,srt().replace('    for v in range(100):\n        for i in range(count[v]):\n            append(out, v)\n','    var v = 99\n    while v >= 0:\n        var i = 0\n        while i < count[v]:\n            append(out, v)\n            i += 1\n        v -= 1\n')],
 'sum of counts':[1,srt().replace(/    list out[^]*/,'    assert sum(count) == len(xs)\n    return 0\n')],
 'sum of counts, wrong':[0,srt().replace(/    list out[^]*/,'    assert sum(count) == len(xs) + 1\n    return 0\n')],
 'conditional':[1,srt().replace('        count[x] += 1','        if x > 3:\n            count[x] += 1')],
 'transfer':[1,`def main(from_: int[0..9], to: int[0..9], x: int[0..100]) -> int:
    var bal: int[=10] = 100
    bal[from_] -= x
    bal[to] += x
    assert sum(bal) == 1000
    return 0
`],
 'another place was written':[0,'def main(xs: int[0..4][50], n: int[0..4], k: int[0..4]) -> int:\n    var a: int[=5] = 3\n    for x in xs:\n        a[x] += 1\n    var all = 0\n    for c in a:\n        all += c\n    let t = a[n]\n    a[k] = 0\n    assert a[n] == t\n    return all\n'],
 'transfer that loses':[0,`def main(from_: int[0..9], to: int[0..9], x: int[0..100]) -> int:
    var bal: int[=10] = 100
    bal[from_] -= x
    bal[to] += x - 1
    assert sum(bal) == 1000
    return 0
`],
 'transfers':[1,`def main(moves: int[0..999][300]) -> int:
    var bal: int[=10] = 100
    for m in moves:
        let a = m % 10
        let b = m / 10 % 10
        let x = m / 100
        if bal[a] >= x:
            bal[a] -= x
            bal[b] += x
    assert sum(bal) == 1000
    return 0
`],
 'swap keeps the sum':[1,`def main(n: int[0..9], k: int[0..9]) -> int:
    var a: int[=10] = 7
    a[2] += n
    let before = sum(a)
    let t = a[n]
    a[n] = a[k]
    a[k] = t
    assert sum(a) == before
    return 0
`],
 'half a swap':[0,`def main(n: int[0..9], k: int[0..9]) -> int:
    var a: int[=10] = 7
    a[2] += n
    let before = sum(a)
    a[n] = a[k]
    assert sum(a) == before
    return 0
`],
 'two passes over an input':[1,`def main(w: int[0..50][40]) -> int:
    let total = sum(w)
    var left = total
    for x in w:
        left -= x
        assert left >= 0
    assert left == 0
    return 0
`],
 'two passes, input below zero':[0,`def main(w: int[-1..50][40]) -> int:
    let total = sum(w)
    var left = total
    for x in w:
        left -= x
        assert left >= 0
    return 0
`],
 'room by the sum':[1,`def main(w: int[0..50][40]) -> int:
    if sum(w) > 100:
        return 0
    list out: int[100] = []
    for i in range(len(w)):
        for j in range(w[i]):
            append(out, i)
    return len(out)
`],
 'weighted choice':[1,`def main(w: int[0..50][40], r: int) -> int:
    let total = sum(w)
    if r < 0 or r >= total:
        return 0
    var left = r
    for i in range(len(w)):
        if left < w[i]:
            return i
        left -= w[i]
    assert false
    return 0
`],
 'weighted choice, one too far':[0,`def main(w: int[0..50][40], r: int) -> int:
    let total = sum(w)
    if r < 0 or r > total:
        return 0
    var left = r
    for i in range(len(w)):
        if left < w[i]:
            return i
        left -= w[i]
    assert false
    return 0
`],
 'a free place':[1,`def main(xs: int[0..19][19]) -> int:
    var used: bool[=20] = false
    for x in xs:
        used[x] = true
    var free = -1
    for i in range(20):
        if not used[i]:
            free = i
    assert free >= 0
    return free
`],
 'no free place':[0,`def main(xs: int[0..19][20]) -> int:
    var used: bool[=20] = false
    for x in xs:
        used[x] = true
    var free = -1
    for i in range(20):
        if not used[i]:
            free = i
    assert free >= 0
    return free
`],
 'looks at 19 of 20':[0,`def main(xs: int[0..19][19]) -> int:
    var used: bool[=20] = false
    for x in xs:
        used[x] = true
    var free = -1
    for i in range(19):
        if not used[i]:
            free = i
    assert free >= 0
    return free
`],
 'found flag':[1,`def main(xs: int[0..19][19]) -> int:
    var used: bool[=20] = false
    for x in xs:
        used[x] = true
    var found = false
    for i in range(20):
        if not used[i]:
            found = true
    assert found
    return 0
`],
 'dijkstra':[1,`def main(w: int[1..100][=8][=8], goal: int[0..7]) -> int:
    var dist: int[=8] = 1000000
    var done: bool[=8] = false
    dist[0] = 0
    for turn in range(8):
        var u = -1
        for v in range(8):
            if not done[v] and (u < 0 or dist[v] < dist[u]):
                u = v
        done[u] = true
        for v in range(8):
            if not done[v] and dist[u] + w[u][v] < dist[v]:
                dist[v] = dist[u] + w[u][v]
    return dist[goal]
`],
};P['dijkstra, one turn too many']=[0,P.dijkstra[1].replace('for turn in range(8)','for turn in range(9)')];
P['least free, with break']=[1,P['a free place'][1].replace('            free = i\n','            free = i\n            break\n')];
P['least free, while']=[1,`def main(xs: int[0..19][19]) -> int:
    var used: bool[=20] = false
    for x in xs:
        used[x] = true
    var i = 0
    while used[i]:
        i += 1
    return i
`];
P['free, from above']=[1,P['a free place'][1].replace('range(20)','range(19, -1, -1)')];P['free, from 1']=[0,P['a free place'][1].replace('range(20)','range(1, 20)')];P['free, 18 from 1']=[1,P['a free place'][1].replace('range(20)','range(1, 20)').replace('[19]','[18]')];
P['a count below zero']=[0,`def main(xs: int[0..4][4], n: int[0..3], m: int[0..4]) -> int:
    var a: int[=5] = 0
    for x in xs:
        a[x] += 1
        a[m] -= 1
    list out: int[3] = []
    for v in range(5):
        var i = 0
        while i < a[v]:
            append(out, i)
            i += 2
    return len(out)
`];
for(const [name,[want,s]] of Object.entries(P)){const c=R.check(s);ok(c.ok===!!want,name,'gives',c.code,c.line,c.message);if(!want)ok(['Capacity','Assertion','OutOfBounds'].includes(c.code),name,'gives',c.code)}
// How long they take: the elements pay for the loops inside, whatever the loop looks like. The worst real run comes up to the limit.
const two=srt().replace(/    list out[^]*/,'    var t = 0\n    for v in range(100):\n        for i in range(count[v]):\n            t += 1\n        for i in range(count[v]):\n            t += v\n    return t\n');
for(const [name,s,a,b] of [['counting sort',P['counting sort'][1],13,709],['with while',P.while[1],13,908],['two loops',two,16,1205],['a way out',two.replace('            t += v\n','            if t > 70:\n                return t\n'),18,1205]]){
 // Leave enough time for the three minimum samples on a busy CI host.
 const r=C.study(s,{budget:5000,beyond:false}),f=r.functions.at(-1);ok(f.time==='\u0398(len(xs))'||f.time==='O(len(xs))',name,f.time);ok(f.both.time.limit!=null&&Number(f.both.time.limit)<=500*a+b,name,f.both.time.limit);
 ok(f.points.length>2,name,'runs');for(const p of f.points)ok(p.steps<=p.limit&&p.words<=p.room,name,p.steps,p.limit);
}
// Every run stays below the limit, also where the elements do not pay for everything.
const paid=(name,body,full,most,fill=1)=>{const s='def main(xs: int[0..4][100], n: int[0..4]) -> int:\n    var a: int[=5] = '+fill+'\n    var t = 0\n'+body+'    return t\n',f=C.study(s,{budget:300,beyond:false}).functions.at(-1),M={};
 V.execute(R.compile(s),[Array(100).fill(full),full],{meter:M});if(most)ok(f.both.time.limit<=most,name,'at most',f.both.time.limit);ok(f.both.time.limit==null||M.steps<=f.both.time.limit,name,M.steps,f.both.time.limit);for(const p of f.points||[])ok(p.steps<=p.limit&&p.words<=p.room,name,p.steps,p.limit)};
paid('some elements fall below zero','    for x in xs:\n        a[x] += 1\n        a[n] -= 1\n    for i in range(sum(a)):\n        t += 1\n    for i in range(a[0]):\n        t += 1\n        for j in range(100):\n            t += 1\n',0n);
paid('a loop after another','    for x in xs:\n        a[x] += 1\n    for v in range(5):\n        for i in range(a[v]):\n            t += 1\n        if v != 2:\n            for i in range(len(xs)):\n                t += v\n                t -= 1\n        for k in range(2):\n            t += 1\n',0n,5700n,0);
// What the programs give, against JavaScript. An assert is only for the proof: a run does nothing for it.
let seed=7;const rnd=n=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)%n};
const run=(name,...args)=>{const s=typeof name==='string'?P[name][1]:name[1],r=V.execute(R.compile(s),args.map(x=>Array.isArray(x)?x.map(BigInt):BigInt(x)));ok(r.ok,name,r.code);return r.value};
const sorted=srt().replace('return len(out)','var t = 0\n    for x in out:\n        t = (t * 101 + x) % 1000003\n    return t'),hash=xs=>xs.reduce((t,x)=>(t*101+x)%1000003,0);
for(let i=0;i<60;i++){
 const xs=Array.from({length:i<3?i*250:rnd(501)},()=>rnd(i%2?100:3));
 for(const [s,f] of [[sorted,a=>a.sort((x,y)=>x-y)],[sorted.replace('in range(100)','in range(99, -1, -1)'),a=>a.sort((x,y)=>y-x)]])ok(run([0,s],xs)===BigInt(hash(f(xs.slice()))),'sorted',xs);
 const w=Array.from({length:rnd(41)},()=>rnd(51)),all=w.reduce((a,b)=>a+b,0),r=rnd(all+1);let left=r,at=0;while(at<w.length&&left>=w[at])left-=w[at++];
 ok(run('weighted choice',w,r)===BigInt(r>=all?0:at),'choice',w,r);
 const used=Array.from({length:rnd(20)},()=>rnd(20)),free=[...Array(20).keys()].filter(x=>!used.includes(x));
 ok(run('a free place',used)===BigInt(free.at(-1)),'free',used);ok(run('least free, while',used)===BigInt(free[0]),'least free',used);ok(run('free, from above',used)===BigInt(free[0]),'free from above',used);
 const g=Array.from({length:64},()=>1+rnd(100)),goal=rnd(8),d=Array(8).fill(1e6);d[0]=0;for(let k=0;k<8;k++)for(let u=0;u<8;u++)for(let v=0;v<8;v++)d[v]=Math.min(d[v],d[u]+g[u*8+v]);
 ok(run('dijkstra',g,goal)===BigInt(d[goal]),'dijkstra');
}
ok(!JSON.stringify(R.compile(P['sum of counts'][1]).map(f=>f.body),(k,v)=>typeof v==='bigint'?String(v):v).includes('total'),'an assert leaves no work behind');
console.log('PASS '+checks+' checks of what the elements of an array add up to.');
