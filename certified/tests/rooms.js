// Functions that call themselves and append to a list of their caller, without a look at its length. The room is what they ask of
// their callers: a free place for each element that is not marked yet, for each step still to go, or for one more.
const path=require('path'),at=process.argv.indexOf('--src'),src=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]);
const R=require(src+'/engine.js'),V=require(src+'/vm.js'),C=require(src+'/cost.js');let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
const P={},no={};
const main5='def main(road: int[0..1][=5][=5]) -> int:\n    var seen: bool[=5] = false\n    list order: int[5] = []\n';
const vis='def visit(road: int[0..1][=5][=5], seen: bool[=5], order: int[5], here: int[0..4]):\n    if seen[here]:\n        return\n    seen[here] = true\n    for there in range(5):\n        if road[here][there] == 1:\n            visit(road, seen, order, there)\n    append(order, here)\n';
P.topo=vis+main5+'    for s in range(5):\n        visit(road, seen, order, s)\n    return len(order)\n';
P.topo_look=vis+main5+'    for s in range(5):\n        if not seen[s]:\n            visit(road, seen, order, s)\n    return len(order)\n';
P.looks_first=vis.replace('    if seen[here]:\n        return\n','').replace('if road[here][there] == 1:','if road[here][there] == 1 and not seen[there]:')+main5+'    for s in range(5):\n        if not seen[s]:\n            visit(road, seen, order, s)\n    return len(order)\n';
P.subsets='def go(xs: int[10], i: int, path: int[10], goal: int) -> int:\n    if i >= len(xs) or i < 0:\n        return 1 if sum(path) == goal else 0\n    var n = go(xs, i + 1, path, goal)\n    append(path, xs[i])\n    n += go(xs, i + 1, path, goal)\n    pop(path)\n    return n\ndef main(xs: int[10], goal: int) -> int:\n    list path: int[10] = []\n    return go(xs, 0, path, goal)\n';
P.down='def f(q: int[9], n: int):\n    if n <= 0:\n        return\n    append(q, n)\n    f(q, n - 1)\ndef main(n: int[0..9]) -> int:\n    list q: int[9] = []\n    f(q, n)\n    return len(q)\n';
P.up='def f(q: int[9], n: int):\n    if n > 0:\n        f(q, n - 1)\n        append(q, n)\ndef main(n: int[0..9]) -> int:\n    list q: int[9] = []\n    f(q, n)\n    return len(q)\n';
P.perms='def perms(xs: int[6], used: bool[=6], path: int[6], out: int[=1]):\n    if len(path) >= len(xs):\n        out[0] += 1\n        return\n    for i in range(len(xs)):\n        if not used[i]:\n            used[i] = true\n            append(path, xs[i])\n            perms(xs, used, path, out)\n            pop(path)\n            used[i] = false\ndef main(xs: int[6]) -> int:\n    var used: bool[=6] = false\n    var out: int[=1] = 0\n    list path: int[6] = []\n    perms(xs, used, path, out)\n    return out[0]\n';
P.two='def visit(road: int[0..1][=5][=5], seen: bool[=5], pre: int[5], post: int[5], here: int[0..4]):\n    if seen[here]:\n        return\n    seen[here] = true\n    append(pre, here)\n    for there in range(5):\n        if road[here][there] == 1:\n            visit(road, seen, pre, post, there)\n    append(post, here)\n'+main5.replace('order','pre')+'    list post: int[5] = []\n    for s in range(5):\n        visit(road, seen, pre, post, s)\n    return len(pre) * 10 + len(post)\n';
P.flood='def fill(g: int[0..9][=6][=6], r: int, c: int, cells: int[0..35][36]):\n    if r < 0 or r >= 6 or c < 0 or c >= 6:\n        return\n    if g[r][c] != 0:\n        return\n    g[r][c] = 5\n    append(cells, r * 6 + c)\n    fill(g, r + 1, c, cells)\n    fill(g, r - 1, c, cells)\n    fill(g, r, c + 1, cells)\n    fill(g, r, c - 1, cells)\ndef main(g: int[0..9][=6][=6]) -> int:\n    var h = g\n    list cells: int[0..35][36] = []\n    fill(h, 0, 0, cells)\n    return len(cells)\n';
P.count='def visit(road: int[0..1][=5][=5], seen: bool[=5], order: int[5], here: int[0..4]) -> int:\n    if seen[here]:\n        return 0\n    seen[here] = true\n    append(order, here)\n    var n = 1\n    for there in range(5):\n        if road[here][there] == 1:\n            n += visit(road, seen, order, there)\n    return n\n'+main5+'    let n = visit(road, seen, order, 0)\n    return n * 10 + len(order)\n';
P.inorder='def walk(left: int[-1..19][=20], right: int[-1..19][=20], seen: bool[=20], v: int[-1..19], out: int[20]):\n    if v < 0:\n        return\n    if seen[v]:\n        return\n    seen[v] = true\n    walk(left, right, seen, left[v], out)\n    append(out, v)\n    walk(left, right, seen, right[v], out)\ndef main(left: int[-1..19][=20], right: int[-1..19][=20]) -> int:\n    var seen: bool[=20] = false\n    list out: int[20] = []\n    walk(left, right, seen, 0, out)\n    return len(out)\n';
no.nomark=P.topo.replace('    seen[here] = true\n','    seen[(here + 1) % 5] = true\n');
no.twice=P.topo.replace('    append(order, here)\n','    append(order, here)\n    append(order, here)\n');
no.small=P.topo.replace('list order: int[5] = []','list order: int[5] = [1]');
no.unmark=P.topo.replace('    append(order, here)\n','    append(order, here)\n    seen[here] = false\n');
no.clear=P.topo.replace('        visit(road, seen, order, s)\n','        seen[0] = false\n        visit(road, seen, order, s)\n');
no.down=P.down.replace('int[0..9]) ->','int[0..10]) ->');no.up=P.up.replace('int[0..9]) ->','int[0..10]) ->');
no.sub=P.subsets.replace('path: int[10], goal: int) ->','path: int[9], goal: int) ->').replace('list path: int[10]','list path: int[9]');
no.poptwice=P.subsets.replace('    pop(path)\n','    pop(path)\n    pop(path)\n');
no.nopop=P.subsets.replace('    pop(path)\n','');
no.appendsecond=P.perms.replace('            pop(path)\n','            pop(path)\n            pop(path)\n');

no.two_lists=P.two.replace('post: int[5], here','post: int[4], here').replace('list post: int[5]','list post: int[4]');
no.full_first=P.down.replace('    list q: int[9] = []\n','    list q: int[9] = [1]\n');
no.again=P.down.replace('    f(q, n)\n    return len(q)','    f(q, n)\n    f(q, n)\n    return len(q)');
no.looks_elsewhere=P.looks_first.replace('        if not seen[s]:\n            visit(','        if not seen[0]:\n            visit(');
P.from_0=P.looks_first.replace('    for s in range(5):\n        if not seen[s]:\n            visit(road, seen, order, s)\n','    visit(road, seen, order, 0)\n');
no.from_1=P.from_0.replace('    list order','    seen[1] = true\n    list order');
no.looks_wrong=P.looks_first.replace('        if not seen[s]:\n            visit(','        if seen[s]:\n            visit(').replace('    for s in range(5):\n','    visit(road, seen, order, 0)\n    for s in range(5):\n');
no.looks_inside=P.looks_first.replace('and not seen[there]:','and not seen[here]:');
P.sure=P.down.replace('    f(q, n)\n    return','    clear(q)\n    f(q, n)\n    return').replace('= []','= [4]');
P.one_more='def f(q: int[9], n: int):\n    append(q, n)\n    if n > 0 and len(q) < 9:\n        f(q, n - 1)\ndef main(n: int) -> int:\n    list q: int[9] = []\n    f(q, n)\n    return len(q)\n';
no.one_more=P.one_more.replace('len(q) < 9','len(q) < 10').replace('= []','= [1]');
P.helper=P.topo.replace('def main(','def all(road: int[0..1][=5][=5], seen: bool[=5], order: int[5], s: int):\n    if s < 0 or s >= 5:\n        return\n    visit(road, seen, order, s)\n    all(road, seen, order, s - 1)\ndef main(').replace(/    for s in range\(5\):\n        visit\(road, seen, order, s\)\n/,'    all(road, seen, order, 4)\n');
no.helper=P.helper.replace('list order: int[5] = []','list order: int[5] = [3]');
no.below_zero=P.up.replace('    f(q, n)\n    return','    f(q, n - 12)\n'+'    append(q, 1)\n'.repeat(10)+'    return');
P.below_zero=no.below_zero.replace('    append(q, 1)\n','');
// Three states: 0 is new, 1 is open and 2 is done. The program tests 1 and 2 only.
P.states=`def visit(e: int[0..1][=5][=5], state: int[0..2][=5], order: int[5], u: int[0..4]) -> bool:
    if state[u] == 1:
        return false
    if state[u] == 2:
        return true
    state[u] = 1
    for v in range(5):
        if e[u][v] == 1:
            if not visit(e, state, order, v):
                return false
    state[u] = 2
    append(order, u)
    return true
def main(e: int[0..1][=5][=5]) -> int:
    var state: int[0..2][=5] = 0
    list order: int[5] = []
    for u in range(5):
        if not visit(e, state, order, u):
            return -1
    return len(order)
`;
no.new_again=P.states.replace('    state[u] = 2\n','    state[u] = 0\n');
no.no_open=P.states.replace('    if state[u] == 2:\n        return true\n','');
// No element of seen is counted here, but one was read. The search looks at element 0 only, so it may append forever.
no.one_mark=`def visit(road: int[0..1][=4][=4], seen: bool[=4], order: int[4], back: int[3], u: int[0..3]):
    if seen[0]:
        return
    append(back, u)
    for v in range(3):
        if road[u][v] == 1:
            visit(road, seen, order, back, v)
            seen[v] = false
    seen[0] = true
    append(order, u)
def main(road: int[0..1][=4][=4], s: int[0..3]) -> int:
    var seen: bool[=4] = true
    list order: int[4] = []
    list back: int[3] = []
    visit(road, seen, order, back, s)
    var z = 1
    for x in order:
        z = z * 11 + x
    return z

`;
const code={};for(const [k,s] of Object.entries(no)){const c=R.check(s,{machine:false});ok(!c.ok,k,'is accepted');ok(['Capacity','Empty'].includes(c.code),k,c.code,c.message);code[k]=c}
ok(/^visit appends to order, and needs a free place there for each element of seen that is not marked yet/.test(code.small.message)&&code.small.line===13,code.small.message);
ok(/^f appends to q, and there may be no room for that/.test(code.down.message),code.down.message);
// What they give, against JavaScript.
const N=5,search=(e,starts,post=true)=>{const seen=Array(N).fill(0),out=[];const go=u=>{if(seen[u])return;seen[u]=1;if(!post)out.push(u);for(let v=0;v<N;v++)if(e[u*N+v])go(v);if(post)out.push(u)};for(const s of starts)go(s);return out};
const sorted=e=>{const st=Array(N).fill(0),out=[];const go=u=>{if(st[u])return st[u]===2;st[u]=1;for(let v=0;v<N;v++)if(e[u*N+v]&&!go(v))return false;st[u]=2;out.push(u);return true};for(const s of all)if(!go(s))return -1n;return fold(out)};
let seed=5;const rnd=n=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)%n},fold=xs=>xs.reduce((t,x)=>t*7n+BigInt(x)+1n,0n),all=[0,1,2,3,4];
const folded=(s,name='order')=>s.replace(/    return len\((\w+)\)\n$/,(_,n)=>'    var t = 0\n    for x in '+n+':\n        t = t * 7 + x + 1\n    return t\n');
const real={};const run=(k,s,args,want)=>{const f=real[k]??=R.compile(s),r=V.execute(f,args,{});ok(r.ok&&r.value===want,k,JSON.stringify(args,(k,v)=>typeof v==='bigint'?Number(v):v),r.code||r.value,'not',want);(native[k]??={s,runs:[]}).runs.push([args,want])},native={};
for(let i=0;i<25;i++){const e=Array.from({length:N*N},()=>i?rnd(3)?0:1:1),E=e.map(BigInt);for(const k of ['topo','topo_look','looks_first','helper'])run(k,folded(P[k]),[E],fold(search(e,k==='helper'?[4,3,2,1,0]:all)));run('states',folded(P.states),[E],sorted(e));run('states',folded(P.states),[E.map((x,j)=>Math.floor(j/N)<j%N?x:0n)],sorted(e.map((x,j)=>Math.floor(j/N)<j%N?x:0)));run('from_0',folded(P.from_0),[E],fold(search(e,[0])));run('two',P.two,[E],55n);const c=BigInt(search(e,[0],false).length);run('count',P.count,[E],c*11n)}
for(let n=0;n<10;n++){run('down',folded(P.down),[BigInt(n)],fold(Array.from({length:n},(_,i)=>n-i)));run('up',folded(P.up),[BigInt(n)],fold(Array.from({length:n},(_,i)=>i+1)))}
for(let i=0;i<12;i++){const xs=Array.from({length:i%11},()=>rnd(5)-1),goal=rnd(6);let n=0n;for(let m=0;m<1<<xs.length;m++)if(xs.reduce((t,x,j)=>m>>j&1?t+x:t,0)===goal)n++;run('subsets',P.subsets,[xs.map(BigInt),BigInt(goal)],n)}
for(let i=0,f=1;i<6;f*=++i)run('perms',P.perms,[Array(i).fill(3n)],BigInt(f));
{const f=(g)=>{const h=g.slice();let n=0;const go=(r,c)=>{if(r<0||r>5||c<0||c>5||h[r*6+c])return;h[r*6+c]=5;n++;go(r+1,c);go(r-1,c);go(r,c+1);go(r,c-1)};go(0,0);return BigInt(n)};for(let i=0;i<12;i++){const g=Array.from({length:36},()=>i&&!rnd(4)?1:0);run('flood',P.flood,[g.map(BigInt)],f(g))}}
run('inorder',P.inorder,[Array.from({length:20},(_,i)=>i<9?BigInt(2*i+1):-1n),Array.from({length:20},(_,i)=>i<9?BigInt(2*i+2):-1n)],19n);run('sure',P.sure,[7n],7n);run('one_more',P.one_more,[20n],9n);run('one_more',P.one_more,[3n],4n);
// The searches end, and how long they take is known. No run takes more.
for(const k of ['topo','states','looks_first','two','flood','inorder']){const s=P[k].replace(/^def /gm,'halt def '),c=R.check(s);ok(c.ok,k,'halts',c.message);const f=C.study(s,{budget:200,beyond:false}).functions;ok(f.every(x=>x.both.time.limit!=null),k,'no limit');for(const x of f)for(const p of x.points||[])ok(p.steps<=p.limit&&p.words<=p.room,k,x.name,p.steps,p.limit)}
// Whoever runs such a function alone has to bring the room.
{const f=R.compile(P.topo).slice(0,1),e=Array(25).fill(1n),go=(...a)=>V.execute(f,a,{});ok(f[0].pacts.some(j=>j.pre),'asks');ok(go(e,Array(5).fill(0n),[0n,0n,0n,0n,0n],2n,0n).ok,'enough room');const r=go(e,Array(5).fill(0n),[1n,0n,0n,0n,0n],2n,1n);ok(!r.ok&&r.code==='Invalid','too little room',r.code)}
// The native programs, on machine words and with long numbers.
const fs=require('fs'),os=require('os'),cp=require('child_process'),emit=require(src+'/emit.js');
if(!process.argv.includes('--quick')){
 const w=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-rooms-')),lit=x=>Array.isArray(x)?'List{'+x.map(y=>'Z("'+y+'")').join(',')+'}':'Z("'+x+'")',names=Object.keys(native);
 try{
  const lots=[0,1,2].map(l=>names.filter((_,i)=>i%3===l));
  lots.forEach((lot,l)=>{const seen=new Set();let head='',code='',calls='';for(const k of lot){const i=names.indexOf(k),e=emit(native[k].s,'raptor_t'+i),own=e.code.search(e.fast?/\/\/ Checked scalar path/:/static Answer raptor_t\d+/);
   for(const x of e.code.slice(0,own).split(/\n(?=\n)/))if(!seen.has(x)){seen.add(x);head+=x+'\n'}code+='namespace n'+i+' {\n'+e.code.slice(own,e.code.lastIndexOf('__attribute__((hot))')).replace(/^#include.*$/mg,'')+'}\n';
   native[k].runs.forEach(([args],j)=>{for(const f of e.fast?['','_exact']:[''])calls+='{uint64_t k=UINT64_MAX;'+args.map((x,a)=>'const auto x'+a+'='+lit(x)+';').join('')+'Answer r=n'+i+'::raptor_t'+i+f+'('+[...args.map((_,a)=>'x'+a),...e.service?['k']:[]].join(',')+');std::cout<<"'+i+' '+j+' "<<(r?r.value.get_str():std::string(r.error))<<"\\n";}'})}
   fs.writeFileSync(w+'/p'+l+'.cpp',head+'#include <stdint.h>\n#include <algorithm>\n#include <vector>\n'+code+'int main(){'+calls+'}')});
  const out=cp.execFileSync('bash',['-c','for i in 0 1 2;do { g++ -std=c++17 -O1 -w -fsanitize=undefined,address -fno-sanitize-recover=all p$i.cpp -lgmpxx -lgmp -o p$i && ./p$i >o$i; } & l[i]=$!;done;for j in "${l[@]}";do wait $j || exit 1;done;cat o?'],{cwd:w,encoding:'utf8',stdio:['ignore','pipe','inherit'],env:{...process.env,ASAN_OPTIONS:'detect_leaks=0'}}).trim().split('\n');
  ok(out.length>=names.reduce((n,k)=>n+native[k].runs.length,0),'native runs');for(const l of out){const [i,j,v]=l.split(' '),x=native[names[i]].runs[j];ok(v===String(x[1]),'native',names[i],j,'gives',v,'and not',x[1])}
 }finally{fs.rmSync(w,{recursive:true,force:true})}
}
console.log('PASS '+checks+' checks of the room that functions ask of their callers.');
