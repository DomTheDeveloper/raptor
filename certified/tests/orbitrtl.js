'use strict';
// node certified/tests/orbitrtl.js [--assemble] [--synth]
// Icarus Verilog is required. Optional flags add GNU RISC-V binutils and
// a Xilinx 7-series technology map with Yosys.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const path=require('node:path'),{execFileSync}=require('node:child_process');
const generate=require('../src/orbitrtl'),plan=require('../src/orbitplan'),E=require('../src/engine');
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-orbit-rtl-'));
const write=(name,data)=>fs.writeFileSync(path.join(tmp,name),data);
const run=(tool,args)=>execFileSync(tool,args,{cwd:tmp,encoding:'utf8',timeout:180000,maxBuffer:32<<20});
const hex=x=>BigInt.asUintN(64,BigInt(x)).toString(16);
const MAX=(1n<<63n)-1n;

function program(){
  // GNU as -march=rv64i -mabi=lp64 orbit_rv64.S, little-endian words.
  const words=['3a300513','00a51513','14a50513','00a51513','14450513','00a51513',
    '02a00593','00b5000b','00b5050b','01150613','fff00693','00b0068b','00100073'];
  if(process.argv.includes('--assemble')){
    const prefix=process.env.CROSS_COMPILE||'riscv64-unknown-elf-';
    run(prefix+'as',['-march=rv64i','-mabi=lp64',path.join(__dirname,'orbit_rv64.S'),'-o','program.o']);
    run(prefix+'objcopy',['-O','binary','-j','.text','program.o','program.bin']);
    const bin=fs.readFileSync(path.join(tmp,'program.bin'));
    assert.equal(bin.length,4*words.length);
    words.forEach((w,i)=>assert.equal(bin.readUInt32LE(i*4),parseInt(w,16)));
    console.log('PASS GNU as,',words.length,'RV64 instructions');
  }
  write('program.hex',words.concat(Array(32-words.length).fill('0')).join('\n')+'\n');
}

function source(name){
  const src=fs.readFileSync(path.join(__dirname,'../../examples/cycles',name+'.rap'),'utf8');
  const functions=E.take(src);
  const spec=plan(functions.at(-1),functions);
  assert(spec,name+' did not produce an orbit');
  return spec;
}

// Independent full binary lifting oracle. In state mode use the final
// successor directly instead of summing differences.
function vectors({next,weight,limit,result},short){
  limit=BigInt(limit);
  const bits=n=>n.toString(2).length;
  const powers=[next.map((x,i)=>[x,BigInt(weight[i])])];
  for(let j=1;j<bits(limit);j++){
    const prev=powers.at(-1);
    powers.push(prev.map(([v,a])=>[prev[v][0],a+prev[v][1]]));
  }
  function oracle(x,n){
    let sum=0n;
    for(let k=0;n;k++,n>>=1n)if(n&1n){
      const [v,a]=powers[k][x];
      sum+=a;
      x=v;
    }
    return result==='state'?BigInt(x):sum;
  }
  const rows=[];
  function emit(insn,n,s,y,bad,delay){
    rows.push([hex(insn),hex(n),hex(s),hex(y),bad,rows.length%17===0?3:0,delay].join(' '));
  }
  const op=0x00b5050b;
  for(let s=0;s<next.length;s++){
    const seen=new Map();
    let v=s;
    while(!seen.has(v)){seen.set(v,seen.size);v=next[v]}
    const d=BigInt(seen.get(v)),p=BigInt(seen.size)-d;
    const cases=new Set([d-1n,d,d+1n,d+p-1n,d+p,d+p+1n,limit,limit-1n,
      BigInt(s+1)*6364136223846793005n%(limit+1n)]);
    for(let i=0;i<=short;i++)cases.add(BigInt(i));
    for(const n of cases)if(n>=0n&&n<=limit){
      const latency=n===0n?0:n<d?bits(n)+2:n===d?3:Math.ceil(bits(limit)/2)+3;
      emit(op,n,s,oracle(s,n),0,latency);
    }
  }
  for(const [n,s] of [[-1,0],[limit+1n,0],[0,-1],[0,next.length],[1,1n<<40n]])
    emit(op,n,s,0,1,0);
  // Flip every opcode, funct3 and funct7 bit separately. Poison x0 data
  // ports too, so ignoring the source register numbers is observable.
  for(let bit=0;bit<32;bit++)if((0xfe00707f>>>bit)&1)
    emit((op^(1<<bit))>>>0,0,0,0,1,0);
  emit(op&~(31<<15),-1,0,0,0,0);
  emit(op&~(31<<20),0,-1,0,0,0);
  emit(op&~(31<<7),limit,0,oracle(0,limit),0,-1);
  return rows;
}
function simulate(name,spec,short){
  const rows=vectors(spec,short);
  write('vectors.txt',rows.join('\n')+'\n');
  write(name+'.v',generate(spec));
  run('iverilog',['-g2012','-s','orbit_tb','-o','sim',name+'.v',path.join(__dirname,'orbit_rv64.v')]);
  const log=run('vvp',name==='rotor'?['sim','+program']:['sim']);
  assert(log.includes('PASS '+rows.length+' transfers'),log);
  console.log(name,log.trim().split('\n').filter(s=>!/\$finish/.test(s)).join('\n'));
}
try{
  program();
  const rotor=source('rotor'),chain=source('chain');
  assert.equal(chain.result,'state');
  assert.deepEqual(rotor.next,Array.from({length:1009},(_,x)=>(x<512?x*x+11:5*x+77)%1009));
  assert.deepEqual(rotor.weight,rotor.next.map(String));
  assert.deepEqual(chain.next,Array.from({length:1009},(_,x)=>(x*x+7)%1009));
  simulate('rotor',rotor,40);
  simulate('chain',chain,2);
  simulate('mixed',{next:[1,2,3,4,1,6,5,8,7,9,0],weight:[7,-5,3,-11,4,7,-7,-5,7,-1,2],limit:'1000000000000'},128);
  simulate('maxcount',{next:[1,2,3,4,0,5,6],weight:[1,-1,0,-1,0,1,-1],limit:String(MAX)},16);
  simulate('extremes',{next:[0,1,2],weight:[String(MAX),String(-MAX-1n),0],limit:'1'},1);
  simulate('zero',{next:[0],weight:['0'],limit:'0'},0);
  assert.throws(()=>generate({...rotor,next:[]}));
  assert.throws(()=>generate({...rotor,limit:'-1'}));
  assert.throws(()=>generate({...rotor,limit:String(MAX+1n)}));
  assert.throws(()=>generate({...rotor,result:'state'}));
  assert.throws(()=>generate({next:[1],weight:[0],limit:1}));
  if(process.argv.includes('--synth')){
    const log=run('yosys',['-p','read_verilog rotor.v; synth_xilinx -family xc7 -top raptor_orbit_sum -noiopad -noclkbuf; check -assert; stat']);
    console.log(log.slice(log.lastIndexOf('=== raptor_orbit_sum ===')).trim());
  }
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
