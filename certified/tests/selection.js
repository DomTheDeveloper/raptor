'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const cp=require('node:child_process'),R=require('../src/engine'),F=require('../src/freeze');
const emit=require('../src/fast');
const code='def f(a: int[19..40000], b: int[19..40000]):\n    ';
const gap=code+'var x = a % 113\n    var y = b % 113\n    if y < x:\n        return 113 + y - x\n    return y - x';
const tier=code+'if a <= 111:\n        return 3 * a\n    return 333 + (a - 111) * 2';
const [distance,price]=[gap,tier].map((s,i)=>emit(R.compile(s),'raptor_run'+i));
assert(distance.includes(String(113*Math.ceil(40000/113))+'u'));
assert(price.includes('offset0'));
for(const near of [gap.replace('113 + y','112 + y'),gap.replace('b % 113','b % 110'),
                    gap.replaceAll('40000','4294967295')])
  assert(!emit(R.compile(near),'raptor_declined')?.includes(String(113*Math.ceil(40000/113))+'u + uint32_t'));
function freeze(s){
  const f=R.compile(code+s)[0],lines=[];
  const ok=F.residue(f,new Map(f.params.map(p=>[p.name,{id:p.name,lo:19n,hi:40000n}])),l=>lines.push(l));
  if(!ok)assert.deepEqual(lines,[]);
  return lines.join('\n');
}
const delta=freeze('var x = a % 9999\n    return 365*x + x/4 + x/400 - x/100');
const pair=freeze('return a % 5 + a % 2 + b % 3');
assert(delta.includes('uint8_t residueDelta')&&delta.includes('>> 50'));
const widths=[2,4,8,16,65536,2147483648];
const makeWidth=m=>`def width(n: int[0..9223372036854775807]):
    x=n
    w=0
    while x>0:
        w+=1
        x=x/${m}
    return w`;
const bits=widths.map((m,i)=>emit(R.compile(makeWidth(m)),'raptor_width'+i));
const narrow=emit(R.compile(makeWidth(4).replace('9223372036854775807','2147483647')),'raptor_narrow');
assert(narrow.includes('uint32_t digitWord'));
const positive=widths.map((m,i)=>emit(R.compile(makeWidth(m).replace('[0..','[1..')),'raptor_positive'+i));
assert(positive.every(k=>k.includes('64u - __builtin_clzll')&&!k.includes('digitWord')));
assert(bits.every(k=>k.includes('digitBits')));
assert(!emit(R.compile(makeWidth(3))).includes('digitBits'));
const tiny=emit(R.compile(makeWidth(16).replace('9223372036854775807','255')),'raptor_tiny');
assert(!tiny.includes('digitBits')&&!tiny.includes('for (;;)'));
assert(pair.includes('residueValues'));
assert(!freeze('return a % 10001 + b % 7 + a % 3'));
assert(!freeze('return a % 5 + a % 2 + b % 3 + a'));
assert(!freeze('return (a % 139) * (a % 139) + a % 139'));
const tmp=fs.mkdtempSync(path.join(require('os').tmpdir(),'raptor-select-'));
try{
  const binary=path.join(tmp,'check');
  const input=`#include <cassert>
#include <cstdint>
${distance}
${price}
${bits.join('\n')}
${positive.join('\n')}
${tiny}
${narrow}
int64_t predict(uint32_t a){ ${delta} return foldResult; }
int64_t small(uint32_t a,uint32_t b){ ${pair} return foldResult; }
int main(){
  int64_t out;
  for(int64_t n=0;n<=2147483647;n=n*2+1){
    int64_t w=0;
    for(int64_t v=n;v;v/=4)++w;
    assert(raptor_narrow_try(n,&out)&&out==w);
  }
  for(int n=0;n<256;++n)assert(raptor_tiny_try(n,&out)&&out==(n>0)+(n>=16));
  ${widths.map((m,i)=>`{
    auto check=[](int64_t n){
      int64_t w=0,out=-1;
      for(int64_t v=n;v;v/=${m}LL)++w;
      assert(raptor_width${i}_try(n,&out)&&out==w);
      out=-1;
      if(n>0)assert(raptor_positive${i}_try(n,&out)&&out==w);
      else assert(!raptor_positive${i}_try(n,&out)&&out==-1);
    };
    for(int i=0;i<63;++i){
      int64_t p=INT64_C(1)<<i;
      check(p-1);check(p);check(p+1);
    }
    check(INT64_MAX);
    out=-1;
    assert(!raptor_width${i}_try(-1,&out)&&out==-1);
  }`).join('\n')}
  for(int a=19;a<=40000;++a){
    int x=a%9999;
    assert(predict(a)==365*x+x/4+x/400-x/100);
    assert(raptor_run1_try(a,19,&out)&&out==2*a+(a>111?111:a));
    for(int b=19;b<=131;++b){
      assert(raptor_run0_try(a,b,&out)&&out==(b%113+113-a%113)%113);
      assert(small(a,b)==a%5+a%2+b%3);
    }
  }
  int64_t outside[]={INT64_MIN,-1,0,18,40001,INT64_MAX};
  for(auto f:{raptor_run0_try,raptor_run1_try})for(auto bad:outside){
    out=-9;
    assert(!f(19,bad,&out)&&!f(bad,19,&out)&&out==-9);
  }
}`;
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-include','initializer_list','-fsanitize=undefined',
     '-fno-sanitize-recover=all','-x','c++','-','-o',binary],{input});
  cp.execFileSync(binary);
  console.log('PASS digit widths, periodic prediction, mixed axes, cyclic distance and checked input pairs');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
