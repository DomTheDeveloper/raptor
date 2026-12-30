'use strict';
// node certified/tests/sound-cross.js --native
// Each generated expression carries an independent BigInt evaluator.
// Use the public exact native entry so word-path declines retry with GMP.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),cp=require('node:child_process');
const R=require('../src/engine'),VM=require('../src/vm'),emit=require('../src/emit');
const dir=process.argv.includes('--native')?fs.mkdtempSync(path.join(os.tmpdir(),'raptor-cross-')):null;
const sign=1n<<63n,wide=1n<<64n,huge=(1n<<127n)+9n;
const x={src:'x',run:a=>a},y={src:'y',run:(a,b)=>b};
const lit=v=>({src:'('+v+')',run:()=>v});
const ops={
 '+':(a,b)=>a+b,'-':(a,b)=>a-b,'*':(a,b)=>a*b,
 '/':(a,b)=>a/b,'%':(a,b)=>a%b,
 min:(a,b)=>a<b?a:b,max:(a,b)=>a>b?a:b
};
function form(op,a,b){
 const src=op.length===1?'('+a.src+' '+op+' '+b.src+')':op+'('+a.src+', '+b.src+')';
 return {src,run:(u,v)=>ops[op](a.run(u,v),b.run(u,v))};
}
const expressions=[
 form('+',x,y),form('-',x,y),form('*',x,y),form('/',x,lit(-1n)),form('%',x,lit(-1n)),
 form('/',form('/',x,lit(-1n)),lit(-17n)),
 form('-',form('+',x,y),y),form('-',form('*',x,x),form('*',y,y)),
 form('+',form('*',x,lit(3n)),form('*',x,lit(4n))),
 form('min',form('max',x,y),lit(sign)),
 form('%',form('+',form('%',x,lit(17n)),lit(17n)),lit(17n))
];
let seed=0x52415054;
function pick(items){
 seed=(Math.imul(seed,1664525)+1013904223)>>>0;
 return items[seed%items.length];
}
function generate(depth){
 if(!depth)return pick([x,y,x,y,lit(-7n),lit(17n),lit(sign-1n),lit(wide-1n)]);
 const op=pick(Object.keys(ops)),a=generate(depth-1);
 const b=op==='/'||op==='%'?lit(pick([-17n,-1n,2n,3n,256n,sign-1n])):generate(depth-1);
 return form(op,a,b);
}
const unique=new Set(expressions.map(e=>e.src));
while(expressions.length<33){
 const e=generate(3);
 if(!/\b[xy]\b/.test(e.src)||unique.has(e.src))continue;
 unique.add(e.src);expressions.push(e);
}
const values=[-huge,-wide,-sign-1n,-sign,-sign+1n,-256n,-17n,-1n,0n,1n,2n,17n,255n,
 1n<<32n,sign-1n,sign,sign+1n,wide-1n,wide,huge];
let checks=0,native=0;
function test(unsigned){
 const source=[
  'def calculate(which, x'+(unsigned?': u64':'')+', y):',
  ...expressions.map((e,i)=>'    if which == '+i+':\n        return '+e.src),
  '    if y != 0:',
  '        if which == '+expressions.length+':',
  '            return x / y',
  '        return x % y',
  '    return 0'
 ].join('\n');
 const optimized=R.compile(source),plain=R.compile(source,{optimize:false});
 const all=[...expressions,form('/',x,y),form('%',x,y)];
 const cases=[];
 for(const [i,e] of all.entries())for(const [j,a] of values.entries()){
  if(unsigned&&(a<0n||a>=wide))continue;
  for(const b of new Set([-1n,0n,values[(j*7+3)%values.length],values[(j*11+9)%values.length]])){
   const args=[i,a,b],label=e.src+' at '+args;
   const want=i>=expressions.length&&!b?0n:e.run(a,b);
   for(const program of [plain,optimized])
    assert.deepEqual(VM.execute(program,args,{}),{ok:true,value:want},label);
   checks++;
   cases.push({input:args.join(' '),label,want});
  }
 }
 if(!dir)return;
 const generated=emit(source);
 assert.ok(generated.ok&&generated.fast,generated.message||'missing word kernel');
 // One process per program, one result per row. No textual conversion via JS Number.
 const code='#define main unused_raptor_cli\n'+generated.code+'\n#undef main\n'+String.raw`
int main(){
    guardHost();
    Z i,x,y;
    while(std::cin>>i>>x>>y){
        Answer r=raptor_run(i,x,y);
        if(!r)return report(r.error);
        std::cout<<r.value<<'\n';
    }
}
`;
 fs.writeFileSync(path.join(dir,'test.cpp'),code);
 cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O2','-fsanitize=undefined',
   '-fsanitize-undefined-trap-on-error','test.cpp','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
 const input=cases.map(c=>c.input).join('\n')+'\n';
 const got=cp.execFileSync(path.join(dir,'check'),[],{input,encoding:'utf8'}).trimEnd().split('\n');
 assert.equal(got.length,cases.length);
 cases.forEach(({label,want},i)=>assert.equal(got[i],String(want),label));
 native+=cases.length;
}
try{test(false);test(true)}
finally{if(dir)fs.rmSync(dir,{recursive:true,force:true})}
console.log('PASS',checks,'BigInt comparisons per VM mode,',native,'native results, seed 0x52415054');
