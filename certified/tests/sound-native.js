'use strict';
// node certified/tests/sound-native.js --native
// An integer that fits a parameter may not fit a local array's storage.
// Check entry validation, signed/unsigned transitions and exact retries.
const assert=require('node:assert/strict'),cp=require('node:child_process');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const R=require('../src/errors'),emit=require('../src/emit');
const dir=process.argv.includes('--native')?fs.mkdtempSync(path.join(os.tmpdir(),'raptor-word-')):null;
const invalid='InvalidError',sign=1n<<63n,wide=1n<<64n,top=1n<<128n;
let checks=0,native=0;
function check(source,cases,options={}){
 const r=emit(source,'raptor_run',options);
 assert.ok(r.ok,r.message);
 if(dir){
  fs.writeFileSync(path.join(dir,'test.cpp'),r.code);
  cp.execFileSync(process.env.CXX||'g++',['-O3','-std=c++17','-Werror','-fsanitize=undefined',
    '-fsanitize-undefined-trap-on-error','test.cpp','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
 }
 for(const [input,want] of cases){
  const arg=Array.isArray(input)?'['+input.join(',')+']':String(input),label=source+'\n'+arg;
  const got=R.run(source,[input]);
  assert.equal(got.ok?got.value:got.code,want,label);checks++;
  if(dir){
   const result=cp.spawnSync(path.join(dir,'check'),[arg],{encoding:'utf8',timeout:10000});
   assert.deepEqual([result.status,result.stdout,result.stderr],
    typeof want==='bigint'?[0,want+'\n','']:[1,'',want+'\n'],label);
   native++;
  }
 }
 return r;
}
const same=values=>values.map(x=>[x,x]);
const sum=t=>'def total(xs: '+t+'[2]):\n    return sum(xs)';
const echo=(source,target)=>'def echo(x: '+source+'):\n    a: '+target+'[=1] = [x]\n    return a[0]';
try{
 const ordinary=check(sum('u128'),[
  [[],0n],[[0n],0n],[[-1n],invalid],[[1n,-1n],invalid],[[sign-1n],sign-1n],
  [[sign],sign],[[wide],wide],[[top-1n,1n],top],[[top],invalid]
 ]);
 assert.ok(ordinary.fast);
 check(sum('int{5..18446744073709551616}'),[[[4n],invalid],[[5n],5n],[[wide],wide],[[wide+1n],invalid]]);
 check(sum('int{-18446744073709551616..-5}'),[[[-4n],invalid],[[-5n],-5n],[[-wide],-wide],[[-wide-1n],invalid]]);
 check(sum('int{18446744073709551616..18446744073709551618}'),[
  [[],0n],[[0n],invalid],[[wide-1n],invalid],[[wide],wide],[[wide+2n],wide+2n],[[wide+3n],invalid]
 ]);
 const words=[0n,1n,sign-1n,sign,wide-1n];
 const store=check(echo('u64','int'),same(words));
 assert.ok(store.fast);
 assert.match(store.code,/> INT64_MAX\) return false;/);
 const larger=[...words,wide,top-1n];
 check(echo('u128','u128'),same(larger));
 check('def grow(x: u128):\n    a: u128[3] = []\n    a.append(x)\n    return a[0]',same(larger));
 check(echo('i128','i128'),same([-top/2n,-wide,-sign,-1n,sign,wide,top/2n-1n]));
 check(echo('int{5..10}','int{5..10}'),same([5n,7n,10n]),{fast:false});
}finally{if(dir)fs.rmSync(dir,{recursive:true,force:true})}
console.log('PASS',checks,'VM checks,',native,'native results for wide array inputs, stores and exact retries');
