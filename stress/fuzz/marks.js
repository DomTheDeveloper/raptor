// node marks.js SEED COUNT [--src DIR]. Programs that mark what they have seen and put it into a list, with every part
// varied: the test, the mark, its place, the start, the room, other changes. Most of them can run out of room. Whatever
// the checker accepts runs on many inputs, also the worst ones, and must never fail.
const path=require('path'),at=process.argv.indexOf('--src'),src=at<0?path.join(__dirname,'../../certified/src'):path.resolve(process.argv[at+1]);
const R=require(src+'/engine.js'),V=require(src+'/vm.js');let seed=Number(process.argv[2]||1);const count=Number(process.argv[3]||300);
const rnd=n=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)%n},of=(...a)=>a[rnd(a.length)],often=(a,...b)=>rnd(3)?a:of(...b);
const N=5;
function program(){
 const kind=rnd(3),bool=kind===0,L=[],w=(d,t)=>L.push('    '.repeat(d)+t);
 const fresh=bool?'not seen[I]':kind===1?often('seen[I] < 0','seen[I] <= 0','seen[I] == -1','seen[I] < 1','seen[I] != 0'):often('seen[I] == 0','seen[I] <= 0','seen[I] != 1','seen[I] < 1');
 const mark=u=>bool?often('true','false','seen[u]'):kind===1?often('seen[u] + 1','0','seen[u]','-1','seen[u] - 1','v','v - 1','n'):often('1','0','v','2','n','seen[u]');
 const start=bool?'false':kind===1?often('-1','0','-2'):often('0','1'),hand=!rnd(3),room=often(N,N-1,N+1,2*N);
 const helper=rnd(5)===0;
 if(helper){w(0,'def touch(a: '+(bool?'bool':'int')+'[=5], i: int):');w(1,'if 0 <= i < 5:');w(2,'a[i] = '+(bool?of('false','true'):of('0','-1','1','a[i]')))}
 w(0,'def main(e: int[0..1][=5][=5], n: int[0..4]) -> int:');
 w(1,'var seen: '+(bool?'bool':'int')+'[=5] = '+start);
 if(hand){w(1,'var q: int[='+room+'] = 0');w(1,'var len_q = '+often(1,0));if(rnd(3))w(1,'q[0] = n')}else w(1,'list q: int['+room+'] = '+often('[n]','[]','[0]','[n, 0]'));
 if(rnd(4))w(1,'seen['+often('n','0')+'] = '+(bool?often('true','false'):kind===1?often('0','-1','1'):often('1','0')));
 w(1,'var at = 0');w(1,'var steps = 0');
 const len=hand?'len_q':'len(q)',pops=!hand&&rnd(3)===0;
 w(1,'while '+(pops?len+' > 0':'at < '+len)+' and steps < 60:');w(2,'steps += 1');w(2,pops?'let u = pop(q)':'let u = q[at]');w(2,'at += 1');
 w(2,'if u < 0 or u >= 5:');w(3,'continue');
 if(rnd(6)===0)w(2,'seen['+of('u','n','4')+'] = '+mark());
 const once=rnd(5)===0;let d=2;
 if(once)w(2,'let v = (u + '+of('1','n')+') % 5');else{w(2,'for v in range(5):');d=3}
 const I=often('v','u','n'),edge='e[u][v] == 1';
 const test=of('AND','AND','NEST','SKIP','OR'),t=fresh.replace('I',I);
 if(test==='AND'){w(d,'if '+of(edge+' and '+t,t+' and '+edge,t)+':');d++}
 else if(test==='OR'){w(d,'if '+edge+' or '+t+':');d++}
 else if(test==='NEST'){w(d,'if '+edge+':');w(d+1,'if '+t+':');d+=2}
 else{w(d,'if '+(bool?'seen['+I+']':'not ('+t+')')+':');w(d+1,'continue')}
 const push=()=>{if(hand){if(rnd(4)===0){w(d,'if len_q < '+room+':');w(d+1,'q[len_q] = v');w(d+1,'len_q += 1')}else{w(d,'q[len_q] = v');w(d,'len_q += 1')}}else w(d,'append(q, v)')};
 const steps=[()=>w(d,'seen['+often('v','u','n')+'] = '+mark()),push];if(rnd(3)===0)steps.reverse();
 if(rnd(7)===0)steps.push(push);if(rnd(7)===0)steps.unshift(()=>w(d,'seen['+of('u','n','v')+'] = '+mark()));
 if(helper)steps.splice(rnd(steps.length+1),0,()=>w(d,'touch(seen, '+of('v','u','n')+')'));
 if(rnd(9)===0)steps.shift();
 for(const f of steps)f();if(!steps.length)w(d,'pass');
 w(1,'return '+len+' * 100 + at');return L.join('\n')+'\n';
}
const inputs=[];for(let i=0;i<24;i++)inputs.push([Array.from({length:N*N},(_,k)=>BigInt(i<5?1:i<10?rnd(2):+(k%N===(Math.floor(k/N)+1+i)%N||rnd(4)===0))),BigInt(i%N)]);
let ok=0,bad=0,tight=0,seen=new Set();const codes={};
for(let i=0;i<count;i++){
 const s=program();if(seen.has(s))continue;seen.add(s);
 const c=R.check(s);if(!c.ok){codes[c.code]=(codes[c.code]||0)+1;if(['Internal','HostLimit'].includes(c.code)){bad++;console.log('CRASH '+c.message+'\n'+s)}continue}
 ok++;if(!/if len_q </.test(s))tight++;
 const fns=R.compile(s);for(const a of inputs){const r=V.execute(fns,a);if(!r.ok){bad++;console.log('WRONG '+r.code+' at line '+r.line+' for '+a[0].join('')+', '+a[1]+'\n'+s);break}}
}
console.log(JSON.stringify({programs:seen.size,accepted:ok,'without a test of the room':tight,refused:codes,bad}));process.exit(bad?1:0);
