'use strict';
// Exercise the CLI and exact retry paths on the same source and arguments.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const small=require('../certified/src/standalone'),full=require('../certified/src/emit');
const scalar=`halt def price(x: int[0..1000000], y: int[1..999999]) -> int:
    return x - y
`;
const bytes=`halt def pairs(bytes: text) -> int:
    var prev = 13
    var count = 0
    for byte in bytes:
        if prev == 13 and byte == 10:
            count += 1
        prev = byte
    return count
`;
const cycle=`halt def product(k: int[1..1000000]) -> int:
    var n = k % 20
    var p = 1
    while n > 0:
        p = p * n
        n -= 1
    return p
`;
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-cli-'));
let checks=0;
function compare(source,cases){
  const lite=small(source),exact=full(source,'raptor_run',{fast:false});
  assert(lite?.standalone&&exact.ok,source);
  const execs=['standalone','exact'].map((n,i)=>{
    const bin=path.join(tmp,n);
    cp.execFileSync('g++',['-std=c++17','-O3','-march=native','-x','c++','-','-o',bin,
      ...(i?['-lgmpxx','-lgmp']:[])],{input:i?exact.code:lite.code});
    return bin;
  });
  for(const args of cases){
    const results=execs.map(bin=>{
      const r=cp.spawnSync(bin,args,{encoding:'utf8',timeout:10000});
      assert(!r.error&&r.signal===null);
      return [r.status,r.stdout,r.stderr];
    });
    assert.deepEqual(results[0],results[1],String(args).slice(0,100));
    checks++;
  }
}
try{
  const invalid=['',' ','-','+','+-1','++3','3.0','4\n','-0','-7','+0','000','01','+001',
                 '1000001','9223372036854775807','9223372036854775808','9'.repeat(4096),'0'.repeat(4096)+'1'];
  const position=`halt def position(data: text) -> int:
    var s = 0
    var i = 1
    for x in data:
        s += i * x
        i += 1
    return s
`;
  compare(position,[[],['x','y'],[''],['月é'],['abcdef'],
      ...[4095,4096,4097,120000].map(n=>['x'.repeat(n)])]);
  assert(small(position).code.includes('unsigned __int128'));
  assert(!small(position.replace('i += 1','i += 2'))?.code.includes('unsigned __int128'));
  compare(scalar,[[],['1'],['1','1','2'],['0','1'],['1000000','999999'],['-1','bad'],
    ...invalid.flatMap(x=>[[x,'1'],['10',x]])]);
  compare(cycle,[...Array.from({length:100},(_,i)=>[String(50000+i)]),...invalid.map(x=>[x])]);
  compare(bytes,[[],['a','b'],[''],['\n'],['\r\n\r'],['月\n\r\n'],
      ...[31,32,33,63,64,65,4097,100000].map(n=>['x'.repeat(n)+'\r\n'])]);
  for(const s of [scalar.replace('int[0..1000000]','int'),
                  scalar.replace('int[0..1000000]','int[-3..7]'),
                  cycle.replace('% 20','% 23'),
                  scalar.replace('int[0..1000000]','int[0..9223372036854775808]')])
    assert.equal(small(s),null,s);
  console.log(checks+' exact CLI comparisons and 4 fallback checks passed');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
