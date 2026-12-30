'use strict';
/* The fast versions of a program: ranges found for inputs of ordinary size, divisions by a
   product or by a rounded quotient, and both values of an unpredictable if. Every program is
   compiled to C++ and run on inputs around each limit. Its answers must be those of the
   interpreter, which knows nothing of all this.
   tight.js [K/N] runs a part. */
const at=process.argv.indexOf('--src'),src=at>0?require('node:path').resolve(process.argv[at+1]):__dirname+'/../src';
const emit=require(src+'/emit.js'),R=require(src+'/engine.js'),fs=require('node:fs'),path=require('node:path'),{execFileSync}=require('node:child_process');
const [part,parts]=(/^\d+\/\d+$/.test(process.argv[2]||'')?process.argv[2]:'0/1').split('/').map(Number);
let checks=0;const ok=(x,...m)=>{checks++;if(!x)throw Error(m.join(' '))};
const near=(...xs)=>xs.flatMap(x=>[x-1n,x,x+1n]),B=k=>1n<<k;
const edges=[...near(0n,2n,7n,B(20n)-1n,B(31n)-1n,B(32n)-1n,B(53n),B(62n),B(63n)-1n,B(64n)),-B(63n),-B(63n)-1n,-7n,-B(31n)];
const divisors=[...near(2n,B(16n),B(31n)-1n,B(32n),B(61n),B(62n),B(63n)-1n),3n,1000003n,10n**18n+9n].filter(x=>x>0n);
const P=[
 // A divisor that the loop does not change. want lists what the C++ must contain.
 ['same divisor','def main(a: int, m: int) -> int:\n    require m >= 1\n    require a >= 0\n    var x: int = a\n    var s: int = 0\n    for i in range(5):\n        s = s + x % m + x / m % 1000\n        x = x / 3 + i\n    return s\n',[/_t_try/],edges.filter(x=>x>=0n).flatMap(a=>divisors.map(m=>[a,m]))],
 ['products under a divisor','def main(a: int[0..9223372036854775807], m: int[1..9223372036854775807]) -> int:\n    var s: int = 0\n    var x: int = a\n    for i in range(3):\n        s = s + x % m\n        x = x / 2\n    return s\n',[/>> 64\)/],near(1n,2n,B(31n),B(61n),B(62n),B(63n)-2n).flatMap(a=>near(2n,3n,B(31n),B(61n),B(62n),B(63n)-2n).map(m=>[a,m]))],
 // Divisors that change: in the loop itself, or because the function starts over.
 ['a divisor that changes','def main(a: int[0..9223372036854775807], m: int[1..4000000000000000000]) -> int:\n    var s: int = 0\n    var d: int[1..4000000000000000000] = m\n    for i in range(5):\n        s = s + a % d % 1000\n        d = d / 3 + 1\n    return s\n',[],near(1n,B(31n),B(61n),B(63n)-2n).flatMap(a=>near(2n,3n,B(31n),B(61n)).map(m=>[a,m]))],
 ['a divisor of the next call','def f(n: int[0..20], m: int[1..4000000000000000000], a: int[0..9223372036854775807]) -> int:\n    var s: int = 0\n    var x: int = a\n    for i in range(3):\n        s = s + x % m\n        x = x / 2\n    if n == 0:\n        return s % 1000\n    return f(n - 1, m / 3 + 1, a)\ndef main(n: int[0..20], m: int[1..4000000000000000000], a: int[0..9223372036854775807]) -> int:\n    return f(n, m, a)\n',[/again;/],[0n,1n,2n,20n].flatMap(n=>near(2n,B(31n),B(61n)).flatMap(m=>[1n,B(40n)+7n,B(63n)-1n].map(a=>[n,m,a])))],
 // Quotients of doubles, eight at a time.
 ['side by side','def main(p: int[0..4294967295], from_: int[1..4294967000]) -> int:\n    var s: int = 0\n    for i in range(40):\n        let d: int = from_ + i\n        s = s + p % d + p / d\n    return s\n',[/double\(/],near(1n,B(16n),B(31n),B(32n)-2n,4294836225n,999999937n).filter(x=>x<B(32n)).flatMap(p=>[1n,2n,40000n,65500n,65535n,2147483600n,4294966999n,p>2n?p/2n:1n,p>41n&&p<4294967000n?p-20n:1n].map(d=>[p,d]))],
 ['trial division','def main(n: int) -> int:\n    require n >= 0\n    var c: int = 0\n    var p: int = 2\n    while p < n:\n        var hit: int = 1\n        var d: int = 2\n        while d < p:\n            if p % d == 0:\n                hit = 0\n            d = d + 1\n        c = c + hit\n        p = p + 1\n    return c\n',[/double\(/,/_t_try/],[0n,1n,2n,3n,4n,100n,300n].map(n=>[n])],
 // Two values, one of them taken.
 ['either value','def main(n: int, k: int) -> int:\n    require n >= 1\n    var x: int = n\n    var i: int = 0\n    while i < k:\n        if x % 2 == 0:\n            x = x / 2\n        else:\n            x = 3 * x + 1\n        i = i + 1\n    return x\n',[/ \? w\d+ : w\d+;/],[1n,7n,27n,B(31n)-1n,B(62n)-1n,B(62n)+1n,B(63n)-1n,B(63n)-2n,B(64n)+3n,3074457345618258602n,3074457345618258603n,6148914691236517205n].flatMap(n=>[0n,1n,2n,60n].map(k=>[n,k]))],
 ['either value, below zero','def main(n: int, k: int) -> int:\n    var x: int = n\n    var i: int = 0\n    while i < k:\n        if x % 3 == 1:\n            x = x - 9000000000000000000\n        i = i + 1\n    return x\n',[/ \? w\d+ : w\d+;/],edges.flatMap(n=>[1n,3n].map(k=>[n,k]))],
 ['either value, the first overflows','def main(n: int, k: int) -> int:\n    require n >= 0\n    var x: int = n\n    var i: int = 0\n    while i < k:\n        if x % 3 == 2:\n            x = x + 9000000000000000000\n        i = i + 1\n    return x\n',[/ \? w\d+ : w\d+;/],edges.filter(x=>x>=0n).flatMap(n=>[1n,3n].map(k=>[n,k]))],
 ['both overflow','def main(n: int) -> int:\n    var x: int = n\n    if n % 2 == 0:\n        x = n * 4\n    else:\n        x = n * 2 - 1\n    return x\n',[/ \? w\d+ : w\d+;/,/if \(w\d+ \? \S+ : .*\) return false;/],[...edges,...near(B(61n),-B(61n),B(62n),-B(62n))].map(n=>[n])],
 // Halves of a word.
 ['short or long','def main(a: int, b: int) -> int:\n    if b == 0:\n        return 0\n    return a / b * 7 + a % b\n',[/uint32_t\(/],edges.flatMap(a=>[...edges,-1n,1n].map(b=>[a,b]))],
 // Ranges found for ordinary inputs, and what lies beyond them.
 // A checked quadratic sum now avoids the loop even outside the narrow input range.
 ['a sum','def main(n: int, x: int) -> int:\n    var s: int = 0\n    var i: int = 0\n    while i < n:\n        s = s + x * i\n        i = i + 1\n    return s\n',[/Polynomial jump, degree 2, period 1\./,/__builtin_mul_overflow\(pj\d+, pjCount, &pj\d+\)\) return false;/,/return raptor_run_exact\(/],[-1n,0n,1n,2n,50n].flatMap(n=>edges.map(x=>[n,x]))],
 ['the range of a helper','def gcd(a: int, b: int) -> int:\n    var x: int = a\n    var y: int = b\n    while y != 0:\n        let t: int = x % y\n        x = y\n        y = t\n    return x\ndef main(a: int, b: int) -> int:\n    require a >= 1\n    require b >= 1\n    return gcd(a, b) + gcd(b, a % 100 + 1)\n',[/_t_try/],edges.filter(x=>x>0n).flatMap(a=>[1n,2n,B(31n)-1n,B(31n),B(32n)+6n,B(63n)-1n,B(64n)].map(b=>[a,b]))],
 ['a helper that calls itself','def f(n: int, m: int) -> int:\n    require n >= 0\n    require m >= 1\n    if n == 0:\n        return 1 % m\n    return f(n - 1, m) * n % m\ndef main(n: int, m: int) -> int:\n    require n >= 0\n    require m >= 1\n    return f(n, m)\n',[],[0n,1n,5n,300n].flatMap(n=>divisors.map(m=>[n,m]))],
 ['an array','def main(n: int, seed: int) -> int:\n    require n >= 0\n    require seed >= 0\n    var a: int[=64] = 0\n    var i: int = 0\n    while i < n:\n        a[i % 64] = a[(i + seed % 64) % 64] + seed\n        i = i + 1\n    return a[0] + a[63]\n',[],[0n,1n,200n].flatMap(n=>[0n,1n,63n,B(31n)-1n,B(31n),B(62n),B(64n)].map(x=>[n,x]))],
 // Behind x == -5 the ranges leave no number for the divisor. The compiler once divided by the end of that empty range.
 ['a divisor out of reach','halt def main(n: int, z: int) -> int:\n    var x: int = n\n    while x == (-5):\n        x = x + 1\n        x = (x / x)\n    return x\n',[],[...edges,-6n,-5n,-4n].map(n=>[n,0n])],
 /* Programs that count their steps. The last input is the limit. For a >= 0 the first one never calls itself,
    so the prover knows that it halts then. The count has to stay the same. */
 ['steps of calls','mayhalt def main(a: int, b: int) -> int:\n    if a % 2 < 0:\n        return main(a, b - 2)\n    return b * 3 + b % 7\n',[],[...edges,-3n].flatMap(a=>[0n,1n,2n].map(k=>[a,5n,k])),'steps'],
 ['steps of a call that ends','mayhalt def main(a: int, b: int) -> int:\n    if a % 2 < 0:\n        return main(a, b - 2)\n    if b > 7:\n        return main(a, b - 3)\n    return b * 3 + a % 7\n',[],[0n,4n,-3n,-4n,B(31n)-1n,B(31n)].flatMap(a=>[0n,8n,20n].flatMap(b=>[0n,1n,2n,3n,4n,5n,6n].map(k=>[a,b,k]))),'steps'],
 ['steps of a loop','mayhalt def main(n: int) -> int:\n    require n >= 1\n    var x: int = n\n    var c: int = 0\n    while x != 1:\n        if x % 2 == 0:\n            x = x / 2\n        else:\n            x = 3 * x + 1\n        c = c + 1\n    return c\n',[],[1n,2n,3n,27n].flatMap(n=>[0n,1n,2n,6n,7n,8n,110n,111n,112n].map(k=>[n,k])),'steps'],
];
const work=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'tight-'));
try{
 P.forEach(([name,source,want,inputs,steps],k)=>{
  if(k%parts!==part)return;
  const r=emit(source);ok(r.ok&&r.fast&&(!steps||r.service),name,r.message);
  for(const w of want)ok(w.test(r.code),name,'lacks',w);
  // All inputs in one program, under the sanitizers.
  const f=path.join(work,'p'+k),args=inputs.map(xs=>xs.join(' ')).join('\n')+'\n';
  const n=inputs[0].length,call=[...Array(n)].map((_,i)=>'x'+i),main='\n#include <cstdio>\nint main(){std::string s;for(;;){'+call.map(x=>'Z '+x+';if(!(std::cin>>'+x+'))return 0;').join('')+'Answer r=raptor_run('+[...steps?[...call.slice(0,-1),call.at(-1)+'.get_ui()']:call,...r.service&&!steps?['10000000']:[]].join(',')+');if(r)std::cout<<r.value<<"\\n";else std::cout<<r.error<<"\\n";}}\n';
  fs.writeFileSync(f+'.cpp',r.code.replace('int main(int argc','int unused(int argc')+main);
  execFileSync('g++',['-std=c++17','-O2','-fsanitize=undefined,address','-fno-sanitize-recover=all',f+'.cpp','-pthread','-lgmpxx','-lgmp','-o',f]);
  const got=execFileSync(f,{input:args,env:{...process.env,ASAN_OPTIONS:'detect_leaks=0'},maxBuffer:1<<26}).toString().trim().split('\n');
  ok(got.length===inputs.length,name,got.length,inputs.length);
  if(steps){
   ok(got.includes('FuelExhausted'),name,'never reached the step limit');
   ok(got.some(value=>/^-?\d+$/.test(value)),name,'never returned a value');
  }
  inputs.forEach((xs,i)=>{const v=steps?R.run(source,xs.slice(0,-1),{fuel:Number(xs.at(-1))}):R.run(source,xs);ok(got[i]===(v.ok?String(v.value):v.code.replace(/Error$/,'')),name,'main('+xs.join(', ')+')',got[i],'instead of',v.ok?v.value:v.code)});
 });
}finally{fs.rmSync(work,{recursive:true,force:true})}
console.log('PASS '+checks+' checks of the fast versions against the interpreter.');
