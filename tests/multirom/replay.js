'use strict';
// No installed npm packages. Run from any directory with Node, Python,
// Lean and Yosys (including ABC and the iCE40 library) on PATH.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const assert=require('node:assert/strict'),cp=require('node:child_process');
const compile=require('../../certified/src/rom'),R=require('../../certified/src/engine');
const VM=require('../../certified/src/vm');
const root=path.resolve(__dirname,'../..'),tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-rtl-'));
const read=file=>fs.readFileSync(file,'utf8');
const write=(file,data)=>fs.writeFileSync(path.join(tmp,file),data);
const mapped='read_json mapped.json; delete =A:blackbox; read_verilog -defer +/ice40/cells_sim.v';
const prove='sat -verify -seq 2 -prove-skip 1';
const prepare='prep -top raptor_core -flatten; opt';
function yosys(commands){
  const r=cp.spawnSync('yosys',['-p',commands],{cwd:tmp,encoding:'utf8',maxBuffer:8<<20});
  if(r.error)throw r.error;
  assert.equal(r.status,0,r.stdout.slice(-1800)+r.stderr.slice(-1800));
  return r.stdout;
}
function checkDesign(prefix,name){
  const macro='-D'+name.toUpperCase();
  const report=yosys(prefix+'; read_verilog '+macro+' reference.v; prep -top verify -flatten; opt; '+
    prove+' -prove same 1 -show-inputs -show same');
  assert.match(report,/SAT proof finished - no model found: SUCCESS/);
}
function sample(source,design,prefix){
  // Each invocation constrains inputs only at the first edge. Compare the
  // registered answer with the actual source loop running in the exact VM.
  const program=R.compile(source,{identities:false}),{inputs,bits}=design;
  const vectors=[
    inputs.map(()=>0n),inputs.map(()=>1n),inputs.map(p=>(1n<<BigInt(p.bits))-1n),
    inputs.map(p=>1n<<BigInt(p.bits-1)),
    inputs.map((p,i)=>BigInt.asUintN(p.bits,[0x901c3e8an,0xb67dn,0x55n][i])),
    ...inputs.map((_,i)=>inputs.map((p,j)=>i===j?(1n<<BigInt(p.bits))-1n:0n))
  ];
  const commands=[prefix,prepare];
  for(const args of vectors){
    const result=VM.execute(program,args);
    assert(result.ok,JSON.stringify(result.message));
    assert.equal(BigInt.asUintN(bits,result.value),result.value);
    const set=inputs.map((p,i)=>'-set-at 1 '+p.port+' '+p.bits+"'d"+args[i]);
    commands.push(prove+' '+set.join(' ')+' -prove result '+bits+"'d"+result.value);
  }
  const log=yosys(commands.join('; '));
  assert.equal(log.match(/SAT proof finished - no model found: SUCCESS/g)?.length,vectors.length);
  return vectors.length;
}
function example(name,bits,widths){
  const file=path.join(root,'examples',name+'-rtl.rap'),source=read(file);
  const output=path.join(tmp,name+'.v');
  const receipt=JSON.parse(cp.execFileSync('python3',[path.join(root,'raptor'),'emit-rtl',file,'-o',output]));
  const {code,...data}=compile(source);
  assert.deepEqual(receipt,JSON.parse(JSON.stringify(data)));
  assert.equal(read(output),code);
  assert.equal(receipt.bits,bits);
  assert.equal(receipt.latency,1);
  assert.deepEqual(receipt.inputs.map(x=>x.bits),widths);
  assert.deepEqual(receipt.ranges,[{start:'0',count:10000,moments:['10000','49995000','333283335000']}]);
  assert(!code.includes('case ('));
  if(name==='dot16'){
    const retry=cp.spawnSync(process.execPath,[require.resolve('../../certified/src/rom'),file,output]);
    assert.notEqual(retry.status,0);
    assert.match(retry.stderr.toString(),/EEXIST/);
    assert.equal(read(output),code);
  }
  const rtl='read_verilog '+name+'.v';
  checkDesign(rtl,name);
  yosys(rtl+'; synth_ice40 -dsp -top raptor_core -json mapped.json; check -assert');
  const net=JSON.parse(read(path.join(tmp,'mapped.json'))).modules.raptor_core;
  const cells={};
  for(const {type} of Object.values(net.cells))cells[type]=(cells[type]||0)+1;
  assert(cells.SB_MAC16>0&&cells.SB_DFF>0);
  assert(!Object.keys(cells).some(t=>t.includes('RAM')));
  const n=sample(source,receipt,mapped);
  if(name==='dot16')checkDesign(mapped,name);
  console.log(name,'PASS full-domain RTL SAT,',n,'mapped VM checks,',cells);
  if(name==='dot16')console.log('dot16 PASS full-domain mapped SAT');
}
function cases(){
  const valid=[
    'def f(a: u8, b: u8):\n    return a*b+a+b',
    'def f(x: u16):\n    return x % 1',
    'def f(x: u16):\n    return x % 2',
    'def f(x: u16):\n    return x * 0',
    'def f(module: u128):\n    return module',
    'def f(clk: u64, result: u32):\n    return (clk + result) % 4294967296',
    'def f(x: u16):\n    var t = x\n    for i in range(8, 3):\n        t += x*i\n    return t',
    'def f(x: u16):\n    var a = x\n    for i in range(10):\n        a += i*i\n    for j in range(11):\n        a += x*j\n    return a',
    ...['5, 13','5, 18, 3'].map(range=>
      'def f(x: u16, y: u8):\n    a = x\n    b = 0\n    for i in range('+range+'):\n'+
      '        let g = i * i\n        a += (x+i)*(y+i)\n        b = g*y+b\n    return (a+b) % 65536')
  ];
  let n=0;
  for(const source of valid){
    const design=compile(source);
    write('test.v',design.code);
    n+=sample(source,design,'read_verilog test.v');
  }
  const loop='def f(x: u16):\n    a = 0\n    b = 1\n    for i in range(10):\n        ';
  const invalid=[
    'def f():\n    return 0',
    'def f(x: i16):\n    return x',
    'def f(x: int[0..500]):\n    return x',
    'def f(x: nonzero u16):\n    return x',
    'def f(x: u16):\n    require x < 40\n    return x',
    'def f(x: u16):\n    print(x)\n    return x',
    'def f(x: u16):\n    return x % 31',
    'def f(x: u16):\n    return (x % 8) + 4',
    'def f(x: u16):\n    return x - 1',
    'def f(x: u128):\n    return x + 1',
    'def f(x: u16):\n    a = 0\n    for i in range(x):\n        a += i\n    return a',
    ...['a += i*i*i','a += a*i','a += x\n        b += a','a += b\n        b += i',
      'a += i\n        a += x','let g = a*i\n        a += g','a = x'].map(t=>loop+t+'\n    return a+b')
  ];
  for(const source of invalid)assert.throws(()=>require('../../certified/src/polyrtl')(R.compile(source,{identities:false})[0]),undefined,source);
  assert.equal(compile('def f(x: u8):\n    return x*x').entries,256);
  console.log('PASS',n,'additional RTL vs VM checks,',invalid.length,'legacy-backend refusals and byte ROM compatibility');
}
try{
  cp.execFileSync('lean',['-DwarningAsError=true','proofs/multirom/Polynomial.lean'],{cwd:root,stdio:'inherit'});
  console.log('PASS polynomial, fold, width and example Lean proofs');
  fs.copyFileSync(path.join(__dirname,'reference.v'),path.join(tmp,'reference.v'));
  example('dot16',16,[16]);
  example('product',46,[16,16]);
  example('quadratic',32,[32,16,8]);
  cases();
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
