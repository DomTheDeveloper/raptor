'use strict';
// node everyday.js [--src DIR]. Everyday forms, written measures and invariants, and recursion of any shape.
const path=require('path'),at=process.argv.indexOf('--src'),R=require((at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]))+'/errors.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
const D='def f(n: int) -> int:\n',L=(...x)=>x.map(s=>'    '+s+'\n').join('');
const run=(s,a)=>{const c=R.check(s);if(!c.ok)return c.code;const r=R.run(s,a);return r.ok?String(r.value):r.code};
// The order of calls shows in what they print.
const said='def g(n: int) -> int:\n'+L('print(n)','return n')+'\n';
const input=a=>a.map(x=>Array.isArray(x)?x.map(BigInt):typeof x==='string'?x.split(',').map(BigInt):BigInt(x));
// One program for each form, with an answer worked out by hand.
const forms={
 break:D+L('var s: int = 0','for i in range(10):','    if i == n:','        break','    s += i','return s'),
 breakwhile:D+L('var x: int = 0','while x < 100:','    if x * x > n:','        break','    x += 1','return x'),
 continue:D+L('var s: int = 0','for i in range(10):','    if i % 2 == 0:','        continue','    s += i','return s'),
 elif:D+L('if n < 0:','    return -1','elif n == 0:','    return 0','else:','    return 1'),
 bool:D+L('var ok: bool = true','if ok:','    return 1','return 0'),
 boolret:'def even(n: int) -> bool:\n'+L('return n % 2 == 0')+'\n'+D+L('if even(n):','    return 1','return 0'),
 const:'const LIMIT = 10\n\n'+D+L('return n + LIMIT'),
 range2:D+L('var s: int = 0','for i in range(2, 10):','    s += i','return s'),
 range3:D+L('var s: int = 0','for i in range(0, 10, 2):','    s += i','return s'),
 rangedown:D+L('var s: int = 0','for i in range(10, 0, -1):','    s += i','return s'),
 rangen:D+L('var s: int = 0','for i in range(n):','    s += i','return s'),
 power:D+L('return n ** 2'),
 ternary:D+L('return 1 if n > 0 else 0'),
 shift:D+L('return n << 2'),
 bitand:D+L('return n & 7'),
 assert:D+L('assert n * n >= 0','return n'),
 abs:D+L('return abs(n)'),
 modset:D+L('var x: int = n','x %= 5','return x'),
 divset:D+L('var x: int = n','x /= 5','return x'),
 infer:D+L('let x = n + 1','return x'),
 varinfer:D+L('var x = n + 1','x += 1','return x'),
 literal:D+L('let a: int[=3] = [1, 2, 3]','return a[0]'),
 later:'def f(n: int) -> int:\n'+L('return g(n)')+'\ndef g(n: int) -> int:\n'+L('return n + 1')+'\ndef main(n: int) -> int:\n'+L('return f(n)'),
 mutual:'def even(n: int) -> int:\n'+L('require n >= 0','if n == 0:','    return 1','return odd(n - 1)')+'\ndef odd(n: int) -> int:\n'+L('require n >= 0','if n == 0:','    return 0','return even(n - 1)'),
 retarray:'def g(n: int) -> int[=3]:\n'+L('var a: int[=3] = n','return a')+'\n'+D+L('let a: int[=3] = g(n)','return a[0]'),
 mutarray:'def g(a: int[=3]) -> int:\n'+L('a[0] = 1','return 0')+'\n'+D+L('var a: int[=3] = n','return g(a) * 10 + a[0]'),
 array2d:D+L('var a: int[=3][=3] = 0','a[1][1] = n','return a[1][1]'),
 comment:D+L('# hi','return n  # there'),
 chain:D+L('if 0 < n < 10:','    return 1','return 0'),
 multiassign:D+L('var a: int = 1','var b: int = 2','a, b = b, a','return a'),
 notbool:D+L('if not (n > 0):','    return 1','return 0'),
 enumer:'def f(a: int[10]) -> int:\n'+L('var s: int = 0','for i, x in enumerate(a):','    s += i * x','return s'),
 sumcall:'def f(a: int[10]) -> int:\n'+L('return sum(a)'),
 pass:D+L('if n > 0:','    pass','return 0'),
 looptrue:D+L('var x: int = 0','while true:','    x += 1','    if x > 10:','        return x'),
 match:D+L('match n:','    case 0:','        return 1','    case _:','        return 2'),
 minmax:D+L('return max(min(n, 5), 0)'),
 hex:D+L('return 0xff'),underscore:D+L('return 1_000'),
 blank:'# top\n\n'+D+L('','return n',''),
};
const answers={
 break:[[99],45], breakwhile:[[3],2], continue:[[3],25], elif:[[-2],-1], bool:[[3],1], boolret:[[3],0], const:[[3],13], range2:[[3],44],
 range3:[[3],20], rangedown:[[3],55], rangen:[[-3],0], power:[[-3],9], ternary:[[-1],0], shift:[[-3],-12], bitand:[[-3],5], assert:[[3],3],
 abs:[[-3],3], modset:[[-7],-2], divset:[[-7],-1], infer:[[3],4], varinfer:[[3],5], literal:[[3],1], later:[[3],4], mutual:[[3],1],
 retarray:[[3],3], mutarray:[[3],1], array2d:[[3],3], comment:[[3],3], chain:[[10],0], multiassign:[[3],2], notbool:[[3],0], enumer:[[[4,5,6]],17],
 sumcall:[[[4,5,6]],15], pass:[[3],0], looptrue:[[3],11], match:[[0],1], minmax:[[3],3], hex:[[3],255], underscore:[[3],1000], blank:[[3],3],
};
ok(Object.keys(forms).join()===Object.keys(answers).join(),'every form needs an answer');
for(const [name,src] of Object.entries(forms)){
 const [args,want]=answers[name],got=run(src,input(args));
 ok(got===String(want),name,got,'want',want);
}
// Forms together, and the ones that must be refused.
const programs=[
['mutual','def even(n: int) -> bool:\n'+L('require n >= 0','if n == 0:','    return true','return odd(n - 1)')+'\ndef odd(n: int) -> bool:\n'+L('require n >= 0','if n == 0:','    return false','return even(n - 1)')+'\nhalt def main(n: int) -> int:\n'+L('require n >= 0','return 1 if even(n) else 0'),[7],0],
['mutual bad','halt def even(n: int) -> int:\n'+L('require n >= 0','if n == 0:','    return 1','return odd(n - 1)')+'\ndef odd(n: int) -> int:\n'+L('if n == 0:','    return 0','if n < 0:','    return odd2(n)','return even(n - 1)')+'\ndef odd2(n: int) -> int:\n'+L('var x: int = n','while x != 0:','    x -= 1','return 0')+'\ndef main(n: int) -> int:\n'+L('require n >= 0','return even(n)'),[7],'UnboundedError'],
['nested break',D+L('var s = 0','for i in range(5):','    for j in range(n):','        if j > i:','            break','        if j == 2:','            continue','        s += i * j','    s += 1','return s'),[4],5+(1)+(2)+(3+9)+(4+12)],
['breakflag',D+L('var s = 0','for i in range(5):','    var k = 0','    while true:','        k += 1','        if k * k > i:','            break','    s += k','return s'),[4],1+2+2+2+3],
['and hoist',D+L('if n != 0 and (10 / n if n > 0 else 3) == 3:','    return 1','return 0'),[3],1],
['and hoist 0',D+L('if n != 0 and (10 / n if n > 0 else 3) == 3:','    return 1','return 0'),[0],0],
['swap elems','def f(a: int[=3]) -> int:\n'+L('var b = a','b[0], b[2] = b[2], b[0]','return b[0] * 100 + b[1] * 10 + b[2]'),['1,2,3'],321],
['bools',D+L('var ok = n > 3','let odd = n % 2 == 1','ok = ok and not odd','if not ok or odd == true:','    return 5','return 6'),[6],6],
['cases',D+L('match n % 3:','    case 0 | 1:','        return 10','    case 2:','        return 20','    case _:','        return 30'),[5],20],
['cases no default',D+L('match n:','    case 0:','        return 1','return 0'),[5],'UnhandledError'],
['pow neg',D+L('return -2 ** 2 + n ** 3'),[2],4],['shr',D+L('return n >> 1'),[-3],-2],['mask',D+L('return n & 7'),[-1],7],
['ret arr','def g(n: int) -> int[=3]:\n'+L('if n > 0:','    return [n, n + 1, n + 2]','var a: int[=3] = 7','a[1] = n','return a')+'\n'+D+L('let [bad] = 1'),[1],'SyntaxError'],
['ret arr2','def g(n: int) -> int[=3]:\n'+L('if n > 0:','    return [n, n + 1, n + 2]','var a: int[=3] = 7','a[1] = n','return a')+'\n'+D+L('let a = g(n)','var b: int[=3] = g(0 - n)','b = a','return sum(b) + sum(g(0))') ,[1],20],
['ret arr3','def g(n: int) -> int[=3]:\n'+L('if n > 0:','    return [n, n + 1, n + 2]','var a: int[=3] = 7','a[1] = n','return a')+'\n'+D+L('let a = g(n)','var b: int[=3] = g(0 - n)','let c = sum(b)','b = a','return sum(b) + c * 100') ,[1],1306],
['frozen',D+L('let a = [1, 2, 3]','a[0] = 5','return a[0]'),[1],'ImmutableError'],
['assert bad',D+L('assert n > 0','return n'),[1],'AssertionError'],
['assert fact',D+L('if n < 3:','    return 1','assert n * n >= 9','return 10 / n'),[4],2],
['bool num',D+L('let ok = n > 0','return ok + 1'),[1],'TypeMismatchError'],['int as bool',D+L('var ok = true','if n or ok:','    return 1','return 0'),[1],'TypeMismatchError'],
['const','const N = 4\nconst M = N * 2 + 1\n\ndef f(n: int[0..M]) -> int:\n'+L('var a: int[=N] = 0','for i in range(N):','    a[i] = i + n','return a[N - 1] + M'),[1],13],
['down dyn',D+L('var s = 0','for i in range(n, 0, -2):','    s = s * 10 + i','return s'),[5],531],
['down dyn count',D+L('var s = 0','for i in range(n, 0, -1):','    s = s * 10 + i + 1','return s'),[3],432],
['down to computed end',D+L('var s = 0','for i in range(6, n, -2):','    s = s * 10 + i','return s'),[2],64],
['partner without a proof','def even(n: int) -> int:\n'+L('require n >= 0','if n == 0:','    return 1','return odd(n - 1)')+'\ndef odd(n: int) -> int:\n'+L('if n == 0:','    return 0','if n < 0:','    return odd2(n)','return even(n - 1)')+'\ndef odd2(n: int) -> int:\n'+L('var x: int = n','while x != 0:','    x -= 1','return 0')+'\nhalt def main(n: int) -> int:\n'+L('require n >= 0','return even(n)'),[7],'UnboundedError'],
['enumerate break','def f(a: int[10], t: int) -> int:\n'+L('for i, x in enumerate(a):','    if x == t:','        break','    if x == 0:','        continue','    if i == 5:','        return 99','return 7'),['4,5,6',5],7],
['stop fixed',D+L('var m = n','var s = 0','for i in range(m):','    m += 1','    s += 1','return s'),[4],4],
['order','def g(n: int) -> int:\n'+L('print(n)','return n')+'\n'+D+L('return g(1) + (g(2) if n > 0 else g(3))'),[1],3],
['max3',D+L('return max(n, 3, 7) + min(n, 1, 2)'),[9],10],
['for i write',D+L('for i in range(n):','    i = 3','return 1'),[9],'ImmutableError'],
['ternary while',D+L('var x = n','while (x if x > 0 else 0) > 0:','    x -= 1','return x'),[9],'UnsupportedError'],
['list arg','def g(a: int[=2]) -> int:\n'+L('return a[0] - a[1]')+'\n'+D+L('return g([n, 2])'),[9],7],
['record ternary','record P:\n    x: int\n    y: int\n\n'+D+L('var p = P(n, 2)','for i in range(n):','    if i > 3:','        break','    p.x += 1 if i > 0 else 5','let q = p','return q.x + p.y'),[9],9+5+3+2],
['grid',D+L('var g: int[=3][=4] = 0','for i in range(3):','    for j in range(4):','        g[i][j] = i * 10 + j','g[1][2] += 100','g[0][0], g[2][3] = g[2][3], g[0][0]','return g[1][2] + g[0][0] * 1000 + len(g)'),[1],23115],
['grid rows apart',D+L('var g: int[=3][=4] = 0','for i in range(3):','    for j in range(4):','        g[i][j] = i * 10 + j','return g[0][3] * 100 + g[1][0]'),[1],310],
['grid column past its row',D+L('require n >= 0 and n <= 7','let g: int[=3][=4] = 2','return g[0][n]'),[1],'OutOfBoundsError'],
['not and',D+L('if not (n > 0 and n < 5):','    return 1','return 0'),[7],1],
['not or',D+L('if not (n > 0 or n < -5):','    return 1','return 0'),[7],0],
['not over a bool',D+L('let big = n > 5','if not (big and n < 9):','    return 1','return 0'),[2],1],
['partner requires five','def even(n: int) -> int:\n'+L('require n >= 0','if n == 0:','    return 1','return odd(n - 1)')+'\ndef odd(n: int) -> int:\n'+L('require n >= 5','if n <= 1:','    return 0','return even(n - 1)'),[1],'RangeError'],
['partner that may loop','def even(n: int) -> int:\n'+L('var x: int = n','while x < 0:','    x -= 1','if n == 0:','    return 1','return odd(n - 1)')+'\ndef odd(n: int) -> int:\n'+L('require n >= -1','if n <= 0:','    return 0','return even(n - 1)')+'\nhalt def top(n: int) -> int:\n'+L('require n >= 0','return odd(n)')+'\ndef main(n: int) -> int:\n'+L('let a = even(n)','if n < 0:','    return a','return top(n)'),[7],'UnboundedError'],
['break with a test',D+L('var s = 0','for i in range(3):','    var k = 0','    while k < 10:','        k += 1','        if k * k > i:','            break','    s += k','return s'),[1],5],
['partner requires more','def even(n: int) -> int:\n'+L('require n >= 0','if n == 0:','    return 1','return odd(n - 2)')+'\ndef odd(n: int) -> int:\n'+L('require n >= 0','if n == 0:','    return 0','return even(n - 1)'),[1],'RangeError'],
['grid bad col',D+L('var g: int[=3][=4] = 0','for i in range(3):','    for j in range(5):','        g[i][j] = i','return 1'),[1],'OutOfBoundsError'],
['grid guard',D+L('var g: int[=3][=4] = 2','if n >= 0 and n < 3 and g[n][n] == 2:','    return 5','return 1'),[2],5],
['grid param','def h(g: int[=2][=2], i: int[0..1]) -> int:\n'+L('return g[i][1 - i]')+'\n'+D+L('var g: int[=2][=2] = n','g[1][0] = 7','return h(g, 1)'),[2],7],
['grid one index',D+L('var g: int[=2][=2] = n','return g[1]'),[2],'TypeMismatchError'],
['put order',D+L('var a: int[=3] = 0','a[0 if n > 0 else 1] = 4 if n > 5 else 6','return a[0] * 10 + a[1]'),[3],60],
];
for(const [name,src,args,want] of programs){const got=run(src,input(args));ok(got===String(want),name,got,'want',want)}
const ack=['if m == 0:','    return n + 1','if n == 0:','    return f(m - 1, 1)','return f(m - 1, f(m, n - 1))'];
for(const [body,want,value] of [[['return g(4) ** 0'],'4',1],[['return g(4) ** 1 + g(3) ** 2'],'4 3',13],[['return g(1) - (g(2) if n > 0 else g(3))'],'1 2'],[['return g(1) * 5 + (g(2) if n < 0 else g(3)) * g(4)'],'1 3 4'],[['if g(1) == 2 and (g(2) if n > 0 else g(3)) == 2:','    return 1','return 0'],'1']]){
 const lines=[],r=R.run(said+D+L(...body),[5n],{writeLine:x=>lines.push(x)});ok(r.ok&&lines.join(' ')===want&&(value===undefined||r.value===BigInt(value)),body[0],lines.join(' '),'want',want)}
// The answer is the claim that the compiler proves, or no when it must refuse.
const claims={
 'ack no ensure':['halt','halt def f(m: int, n: int) -> int:\n'+L('require m >= 0','require n >= 0',...ack)],
 'mccarthy bare':['halt','halt def f(n: int) -> int:\n'+L('if n > 100:','    return n - 10','return f(f(n + 11))')],
 'mccarthy hint':['halt','halt def f(n: int) -> int:\n'+L('decreases 101 - n','if n > 100:','    return n - 10','return f(f(n + 11))')],
 'mccarthy bad hint':['no','halt def f(n: int) -> int:\n'+L('decreases n','if n > 100:','    return n - 10','return f(f(n + 11))')],
 'mccarthy bad':['no','halt def f(n: int) -> int:\n'+L('if n > 100:','    return n - 11','return f(f(n + 11))')],
 'ack plain':['halt','def f(m: int, n: int) -> int:\n'+L('require m >= 0','require n >= 0',...ack)],
 'ack range fail':['no','halt def f(m: int, n: int) -> int:\n'+L('if m == 0:','    return n + 1','if n == 0:','    return f(m - 1, 1)','return f(m - 1, f(m, n - 1))')],
 'merge':['halt','halt def f(a: int, b: int) -> int:\n'+L('require a >= 0','require b >= 0','if a == 0 or b == 0:','    return 1','let x: int = f(a - 1, b)','return x + f(a, b - 1)')],
 'weighted':['halt','halt def f(a: int, b: int) -> int:\n'+L('require a >= 0','require b >= 0','decreases 2 * a + b','if a == 0:','    return b','if b == 0:','    return f(a - 1, 1) + f(a - 1, 0)','return f(a - 1, b + 1) + 1')],
 'zero':['no','halt def f(n: int) -> int:\n'+L('if n == 0:','    return 0','return f(f(n - 1))')],
 'zero some':['splithalt','splithalt def f(n: int) -> int:\n'+L('if n == 0:','    return 0','return f(f(n - 1))')],
 'nested never':['nohalt','nohalt def f(n: int) -> int:\n'+L('return f(f(n))')],
 'loop hint':['halt','halt def f(a: int, b: int) -> int:\n'+L('require a >= 0','require b >= 0','var x: int = a','var y: int = b','while x > 0:','    invariant x >= 0 and y >= 0','    decreases 3 * x + y','    x -= 1','    y += 2','return y')],
 'loop bad hint':['no','def f(a: int, b: int) -> int:\n'+L('var x: int = a','while x > 0:','    decreases b','    x -= 1','return x')],
 'flag may stay':['no','halt def f(n: int) -> int:\n'+L('var go: int = 1','while go == 1:','    go = n % 2','return go')],
 'flag may stay, some':['splithalt','splithalt def f(n: int) -> int:\n'+L('var go: int = 1','while go == 1:','    go = n % 2','return go')],
 'loop inv false at first':['no','def f(a: int) -> int:\n'+L('var x: int = a','while x > 0:','    invariant x <= 5','    x -= 1','return x')],
 'loop bad inv':['no','def f(a: int, b: int) -> int:\n'+L('var x: int = a','while x > 0:','    invariant x >= 5','    x -= 1','return x')],
 'tail hint':['halt','halt def f(a: int, b: int) -> int:\n'+L('require a >= 0','require b >= 0','decreases 3 * a + b','if a == 0:','    return b','return f(a - 1, b + 2)')],
 'tail hint bad':['no','def f(a: int) -> int:\n'+L('decreases a','if a == 0:','    return 1','return f(a - 1)')],
 'hint name':['halt','halt def f(invariant: int, decreases: int) -> int:\n'+L('var x: int = invariant','while x > 0:','    x -= 1','return decreases')],
};
for(const [name,[want,src]] of Object.entries(claims)){const c=R.check(src),got=c.ok?c.mode:'no';ok(got===want,name,got,c.message,'want',want)}
// The checker once ran these for ever, or failed, while it tried real inputs.
for(const src of ['somehalt def fa(n: int) -> int when n <= 0:\n    if n <= 0:\n        return 2\n    return fb(n + 2)\n\ndef fb(n: int) -> int:\n    if n != 2:\n        return fc(n - 2)\n    return fc(n - 1)\n\nsomehalt def fc(n: int) -> int when n == 0:\n    var x: int = n\n    while x > 0:\n        x += 1\n    if n == 0:\n        return 1\n    return fd(n - 1)\n\nsomehalt def fd(n: int) -> int when n > 0:\n    if n <= 0:\n        return fc(n - 3)\n    return n + 0\n\ndef main(n: int) -> int:\n    return fa(n)\n',
 'def g(n: int) -> int:\n    if n * n == 2:\n        return 1\n    return g(n + n % 2)\n\ndef f(n: int) -> int:\n    return g(n)\n']) {
  // Ordinary functions now require total callees. Both programs have
  // nonterminating inputs, so the unrestricted version must opt in.
  const rejected = R.check(src);
  ok(!rejected.ok && rejected.code === 'UnboundedError', 'expected a termination diagnostic', src);
  const open = R.check(src.replace(/^def /gm, 'mayhalt def '));
  ok(open.ok && open.mode === 'mayhalt', 'refused explicit mayhalt', open.message, src);
}
{const r=R.check('def f(a: int, b: int) -> int:\n    require b >= 1\n    decreases a\n    if b == 0:\n        return f(a, b)\n    if b != 1:\n        return a - 2\n    return f(a - 1, b) + b\n');ok(!r.ok&&r.code==='UnboundedError'&&r.line===3,'a false measure beside a line that cannot run',r.code,r.line)}
console.log('PASS '+checks+' checks of everyday forms, written measures and recursion of any shape.');
