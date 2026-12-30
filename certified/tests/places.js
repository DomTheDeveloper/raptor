'use strict';
// Counts that are turned into places, and counters that all calls of a function share. What is accepted runs against JavaScript.
// Every program with one place too few, a wrong key, a wrong step or a counter that is too small stays refused.
const path=require('path'),at=process.argv.indexOf('--src'),src=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]);
const R=require(src+'/engine.js'),V=require(src+'/vm.js');let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
let seed=7;const rnd=n=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)%n},big=x=>Array.isArray(x)?x.map(big):BigInt(x);
const run=(s,args,want)=>{const r=V.execute(R.compile(s),args.map(big),{});ok(r.ok&&String(r.value)===String(want),JSON.stringify(args),r.code||r.value,'and not',want,'\n'+s)};
const refused=(s,...codes)=>{const c=R.check(s,{machine:false});ok(!c.ok,'accepted\n'+s);ok(codes.includes(c.code),c.code,c.message,'\n'+s)};
const swap=(s,a,b)=>{ok(s.split(a).length===2,'one place for',a,'\n'+s);return s.replace(a,b)};
const end='    var z = 7\n    for y in out:\n        z = (z * 31 + y) % 1000003\n    return z\n',fold=xs=>xs.reduce((z,y)=>(z*31+y)%1000003,7);
const N=12,K=5,head=`halt def main(xs: int[0..${K-1}][=${N}]) -> int:\n    var out: int[=${N}] = 0\n    var c: int[=${K}] = 0\n    for x in xs:\n        c[x] += 1\n`;
const upto=[`    for v in range(1, ${K}):\n        c[v] += c[v - 1]\n`,`    var n = 0\n    for v in range(${K}):\n        n += c[v]\n        c[v] = n\n`,`    for v in range(${K-1}):\n        c[v + 1] += c[v]\n`];
const below=[`    var n = 0\n    for v in range(${K}):\n        let own = c[v]\n        c[v] = n\n        n += own\n`,`    var n = 0\n    for v in range(${K}):\n        n += c[v]\n        c[v] = n - c[v]\n`];
const down=['    for x in xs:\n        c[x] -= 1\n        out[c[x]] = x\n',`    for i in range(${N}):\n        let x = xs[${N-1} - i]\n        c[x] -= 1\n        out[c[x]] = x\n`,`    for i in range(${N-1}, -1, -1):\n        c[xs[i]] -= 1\n        out[c[xs[i]]] = xs[i]\n`];
const up=['    for x in xs:\n        out[c[x]] = x\n        c[x] += 1\n',`    for i in range(${N}):\n        out[c[xs[i]]] = xs[i]\n        c[xs[i]] += 1\n`];
const lists=[...Array(8)].map((_,t)=>Array.from({length:N},(_,i)=>t===0?0:t===1?K-1:t===2?i%K:rnd(K))),sorted=xs=>[...xs].sort((a,b)=>a-b);
for(const [steps,moves] of [[upto,down],[below,up]])for(const a of steps)for(const b of moves){
 const s=head+a+b+end;for(const xs of lists)run(s,[xs],fold(sorted(xs)));
 // One place too few, another array, an element that goes twice, and a change in between.
 refused(swap(s,`out: int[=${N}]`,`out: int[=${N-1}]`),'OutOfBounds');refused(head+a+b+b+end,'OutOfBounds');
 refused(head+a+'    c[1] = '+(moves===down?0:N)+'\n'+b+end,'OutOfBounds');refused(head+b+end,'OutOfBounds');
}
for(const a of upto)for(const b of up)refused(head+a+b+end,'OutOfBounds');
for(const a of below)for(const b of down)refused(head+a+b+end,'OutOfBounds');
// Steps of 2, a step for another element, another key, a new array with too little room, and a loop that changes its ways after two trips.
refused(head+below[0]+swap(up[0],'c[x] += 1','c[x] += 2')+end,'OutOfBounds');refused(head+upto[0]+swap(down[0],'c[x] -= 1','c[x] -= 2')+end,'OutOfBounds');
refused(head+below[0]+swap(up[0],'c[x] += 1','c[1] += 1')+end,'OutOfBounds');refused(head+upto[0]+down[0].replaceAll('c[x]',`c[x * 2 % ${K}]`)+end,'OutOfBounds');
const other=v=>head+`    var p: int[=${K}] = ${v}\n`+up[0].replaceAll('c[x]','p[x]')+'    return out[0]\n';for(const xs of lists)run(other(0),[xs],[...new Set(xs)].at(-1));refused(other(1),'OutOfBounds');
refused(head+below[0]+swap(up[1],'        out[','        if i > 3:\n            c[1] += 1\n        out[')+end,'OutOfBounds');
refused(head+below[0]+up[1]+'        if i > 3:\n            c[1] += 1\n'+end,'OutOfBounds');refused(head+upto[0]+'    for x in xs:\n        out[c[x] - 1] = x\n        c[x] -= 2\n'+end,'OutOfBounds');
const two=swap(swap(head,`xs: int[0..${K-1}][=${N}]`,`xs: int[0..${K-1}][=${N}], ys: int[0..${K-1}][=${N}]`),'c[x] += 1','c[x] += 1');
refused(two+upto[0]+swap(down[0],'for x in xs','for x in ys')+end,'OutOfBounds');
refused(swap(head,'c[x] += 1','c[x] += 2')+below[0]+up[0]+end,'OutOfBounds');
const moved=`def main(xs: int[0..${K-1}][=${N}]) -> int:\n    var a: int[0..${K-1}][=${N}] = 0\n    for i in range(${N}):\n        a[i] = xs[i]\n`+swap(head,'for x in xs','for x in a').split('\n').slice(1).join('\n')+upto[0];
for(const xs of lists)run(moved+down[0].replace('in xs','in a')+end,[xs],fold(sorted(xs)));refused(moved+'    a[3] = 1\n'+down[0].replace('in xs','in a')+end,'OutOfBounds');
const radix=`halt def main(xs: int[0..999][=20]) -> int:
    var a: int[0..999][=20] = 0
    for i in range(20):
        a[i] = xs[i]
    var p = 1
    for d in range(3):
        var c: int[=10] = 0
        for x in a:
            c[x / p % 10] += 1
        for v in range(1, 10):
            c[v] += c[v - 1]
        var out: int[0..999][=20] = 0
        for i in range(19, -1, -1):
            c[a[i] / p % 10] -= 1
            out[c[a[i] / p % 10]] = a[i]
        for i in range(20):
            a[i] = out[i]
        p *= 10
    var z = 7
    for y in a:
        z = (z * 31 + y) % 1000003
    return z
`;
for(let t=0;t<6;t++){const xs=Array.from({length:20},()=>rnd(1000));run(radix,[xs],fold(sorted(xs)))}refused(swap(radix,'c[a[i] / p % 10] -= 1','c[a[i] % 10] -= 1'),'OutOfBounds');
const order=`halt def main(g: int[0..1][=25]) -> int:
    var deg: int[=5] = 0
    for u in range(5):
        for v in range(5):
            if g[u * 5 + v] == 1:
                deg[v] += 1
    list q: int[0..4][5] = []
    for v in range(5):
        if deg[v] == 0:
            append(q, v)
    var h = 0
    while h < len(q):
        let u = q[h]
        h += 1
        for v in range(5):
            if g[u * 5 + v] == 1:
                deg[v] -= 1
                if deg[v] == 0:
                    append(q, v)
    return len(q)
`,kahn=g=>{const d=[0,0,0,0,0];g.forEach((x,i)=>d[i%5]+=x);const q=[0,1,2,3,4].filter(v=>!d[v]);for(let h=0;h<q.length;h++)for(let v=0;v<5;v++)if(g[q[h]*5+v]&&--d[v]===0)q.push(v);return q.length};
for(let t=0;t<12;t++){const g=Array.from({length:25},(_,i)=>t%3?+(Math.floor(i/5)<i%5&&rnd(2)):rnd(2)*rnd(2));run(order,[g],kahn(g))}
refused(swap(order,'int[0..4][5]','int[0..4][4]'),'Capacity');refused(swap(order,'                deg[v] -= 1\n',''),'Capacity');
// A counter that all calls share: the least limit is accepted, and one less is refused.
const limit=(make,most,args,want)=>{run(make(most),args,want);refused(make(most-1),'Range')};
const tree=k=>(leaf,step)=>m=>`def go(n: int[0..4], t: int[0..${m}][=1]):\n    if n == 0:\n        t[0] += ${leaf}\n        return\n    t[0] += ${step}\n`+'    go(n - 1, t)\n'.repeat(k)+`def main() -> int:\n    var t: int[0..${m}][=1] = 0\n    go(4, t)\n    return t[0]\n`;
for(const [k,leaf,step] of [[1,1,1],[1,3,2],[2,1,1],[2,1,2],[3,1,1]]){let T=leaf;for(let i=0;i<4;i++)T=k*T+step;limit(tree(k)(leaf,step),T,[],T)}
limit(m=>`def hanoi(n: int[0..10], a: int, b: int, c: int, moves: int[0..${m}][=1]):\n    if n > 0:\n        hanoi(n - 1, a, c, b, moves)\n        moves[0] += 1\n        hanoi(n - 1, c, b, a, moves)\ndef main() -> int:\n    var moves: int[0..${m}][=1] = 0\n    hanoi(10, 1, 3, 2, moves)\n    return moves[0]\n`,1023,[],1023);
limit(m=>`def go(n: int[0..9], t: int[0..${m}][=1]):\n    if n > 0:\n        t[0] -= 2\n        go(n - 1, t)\ndef main() -> int:\n    var t: int[0..${m}][=1] = ${m}\n    go(9, t)\n    return t[0] + ${18-0} - ${m}\n`,18,[],0);
limit(m=>`def go(row: int[0..3], t: int[0..${m}][=1]):\n    if row == 3:\n        t[0] += 1\n        return\n    for c in range(3):\n        go(row + 1, t)\ndef main() -> int:\n    var t: int[0..${m}][=1] = 0\n    go(0, t)\n    return t[0]\n`,27,[],27);
console.log('PASS '+checks+' checks of counts that become places, and of counters that calls share.');
