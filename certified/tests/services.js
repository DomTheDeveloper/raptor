'use strict';
// node services.js [--src DIR]. Native programs without a halting proof against the interpreter: step limits, streams and refusals.
const fs=require('fs'),os=require('os'),path=require('path'),cp=require('child_process'),at=process.argv.indexOf('--src');
const src=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),R=require(src+'/errors.js'),emit=require(src+'/emit.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
const d=fs.mkdtempSync(path.join(os.tmpdir(),'services-')),examples=path.join(__dirname,'../../examples/'),load=n=>fs.readFileSync(examples+n+'.rap','utf8');
const echo=`mayhalt def echo() -> Result[int]:
    var seen: int = 0
    while true:
        match read_byte():
            ok(b):
                seen += 1
                match write_int(b):
                    ok(sent):
                        seen += 0
                    err(WriteError):
                        return error(EmptyError)
            err(EndOfFileError):
                return seen
            err(ReadError):
                return -2
`;
const programs={
 // name: [source, [[arguments, limit, standard input]]]
 gcd:[load('halting/gcd'),[[[12,18],2],[[12,18],1],[[12,18],0],[[7,7],0],[[0,3],50],[[1,'9223372036854775809'],30],[['-9223372036854775808',1],9]]],
 collatz:[load('halting/collatz'),[[[27],111],[[27],110],[[1],0],[[0],5],[['1000000000000000000000001'],5000]]],
 stream:[load('halting/stream'),[[[5],4],[[-2],0],[['9223372036854775806'],3]]],
 tick:['nohalt def tick():\n    while true:\n        print("tick")\n',[[[],3],[[],0]]],
 quiet:['nohalt def quiet():\n    int k = 0\n    while true:\n        k = 0\n',[[[],1000]]],
 // Numbers leave the machine word: the exact path starts again with the full limit.
 square:['mayhalt def square(n: int) -> int:\n    var x: int = n\n    while x < 1000000000000000000000000000000:\n        x = x * x\n    return x\n',[[[3],6],[[3],5],[[3],7],[[1],40],[[-10],9]]],
 early:['mayhalt def early(n: int, k: int) -> int:\n    for i in range(10):\n        if i == 3:\n            return early(n - 1, k + i)\n        if n < i:\n            return k\n    return 0\n',[[[5,0],9],[[5,0],3],[[5,0],2],[[-1,4],0]]],
 rotate:['mayhalt def rotate(xs: int[3], ys: int[3], n: int) -> int:\n    print(len(xs))\n    if n == 0:\n        return len(ys)\n    return rotate(ys, xs, n - 1)\n',[[[[1,2],[3],3],3],[[[1,2],[3],3],2],[[[],[],-1],5]]],
 swap:['mayhalt def swap(a: int, b: int, n: int) -> int:\n    if n <= 0:\n        return a - b\n    if n > 50:\n        return swap(b, a, n - 2)\n    return swap(b, a + 1, n - 1)\n',[[[1,2,1],1],[[3,8,61],55],[[3,8,61],56],[['10000000000000000000',8,61],56],[['10000000000000000000',8,61],55],[['10000000000000000000',8,59],54],[[3,8,59],54]]],
 point:['record P:\n    x: int\n    y: int\n\nmayhalt def walk(p: P, n: int) -> int:\n    if n == 0:\n        return p.x - p.y\n    return walk(P(p.y, p.x + n), n - 1)\n',[[[1,2,4],4],[[1,2,4],3],[[1,2,-1],30]]],
 divide:['mayhalt def divide(a: int, b: int) -> Result[int]:\n    var x: int = a\n    while x != 1:\n        x = (x / b)?\n    return x\n',[[[8,2],3],[[8,2],2],[[8,0],1],[[8,0],0],[[5,-1],77]]],
 echo:[echo,[[[],10,'hi\n'],[[],4,'hi\n'],[[],3,'hi\n'],[[],2,'hi\n'],[[],9,'']]],
 once:['def once() -> int:\n    match read_byte():\n        ok(b):\n            return b\n        err(EndOfFileError):\n            return -1\n        err(ReadError):\n            return -2\n',[[[],undefined,'A'],[[],undefined,'']]]};
const text=a=>Array.isArray(a)?'['+a+']':String(a);
async function build(name,[source]){
 // Count steps even where the compiler could prove that a loop ends.
 const e=emit(source,undefined,{prove:false});ok(e.ok,name,e.message);
 ok(!!e.service===/^(mayhalt|nohalt|splithalt|somehalt) def|^def (?!once|h\()/m.test(source),name,'service flag');
 const file=path.join(d,name);fs.writeFileSync(file+'.cpp',e.code);
 await new Promise((yes,no)=>cp.execFile('g++',['-std=c++17','-O1','-Wall','-Werror','-Wno-unused-but-set-variable','-fsanitize=address,undefined','-fno-sanitize-recover=all',file+'.cpp','-lgmpxx','-lgmp','-o',file],(e,_,err)=>e?no(Error(name+'\n'+err.slice(0,3000))):yes()));
}
const env={...process.env,ASAN_OPTIONS:'detect_leaks=0'};
const native=(name,args,stdin='')=>{const r=cp.spawnSync(path.join(d,name),args,{env,input:stdin,timeout:60000});return {code:r.status,out:String(r.stdout),err:String(r.stderr)}};
(async()=>{try{
 const all=Object.entries(programs);
 for(let i=0;i<all.length;i+=4)await Promise.all(all.slice(i,i+4).map(([n,p])=>build(n,p)));
 for(const [name,[source,cases]] of all)for(const [args,limit,stdin] of cases){
  const bytes=Buffer.from(stdin??'');let next=0,out='';const say=x=>{out+=x+'\n';return true};
  const r=R.run(source,args.map(a=>Array.isArray(a)?a.map(BigInt):BigInt(a)),{prove:false,fuel:limit,writeLine:say,writeInt:say,readByte:()=>next<bytes.length?bytes[next++]:-1});
  const n=native(name,[...args.map(text),...limit===undefined?[]:[String(limit)]],stdin),want=r.ok?out+r.value+'\n':out,why=[name,JSON.stringify(args),limit,JSON.stringify(n),r.code];
  ok(n.code===(r.ok?0:1)&&n.out===want&&n.err===(r.ok?'':r.code+'\n'),...why);
 }
 // The limit is optional, is a plain nonnegative integer and has a ceiling.
 ok(native('gcd',['12','18']).out==='6\n','no limit');
 for(const [args,want] of [[['12','18','-1'],'PolicyError'],[['12','18','1.5'],'PolicyError'],[['12','18',''],'PolicyError'],[['12','18','9223372036854775808'],'PolicyError'],[['12'],'ArityError'],[['12','18','3','4'],'ArityError'],[['x','18','3'],'NumberFormatError']]){
  const n=native('gcd',args);ok(n.code===1&&n.out===''&&n.err.startsWith(want),args,JSON.stringify(n));
 }
 ok(native('gcd',['12','18','9223372036854775807']).out==='6\n','largest limit');
 // A reader that leaves ends a forever program that prints.
 {const r=cp.spawnSync('bash',['-c','"$0" 1 9223372036854775807 | head -n 2',path.join(d,'stream')],{env,timeout:20000});ok(String(r.stdout)==='1\n2\n'&&r.status===0,'closed output',r.status)}
 // Printed lines arrive before the program waits, and failed output is reported to the program.
 {const r=cp.spawnSync('bash',['-c','printf x | "$0" 9 > /dev/full',path.join(d,'echo')],{env});ok(String(r.stderr)==='EmptyError\n'&&r.status===1,'full disk',r.stderr)}
 {const r=cp.spawnSync('bash',['-c','"$0" 9 <&-',path.join(d,'echo')],{env});ok(String(r.stdout)==='-2\n','no input stream',r.stdout)}
 console.log('PASS '+checks+' native checks of programs without a halting proof.');
}finally{fs.rmSync(d,{recursive:true,force:true})}})().catch(e=>{console.error(e.message);process.exitCode=1});
