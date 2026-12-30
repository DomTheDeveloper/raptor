'use strict';
// Requires Node and Yosys (the ABC and iCE40 library are used for mapping).
const fs=require('node:fs'),path=require('node:path'),os=require('node:os'),cp=require('node:child_process');
const assert=require('node:assert/strict'),compile=require('../../certified/src/rom'),ring=require('../../certified/src/ringrtl');
const R=require('../../certified/src/engine'),VM=require('../../certified/src/vm');
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-ringrtl-'));
const root=path.resolve(__dirname,'../..');
const write=(name,data)=>fs.writeFileSync(path.join(tmp,name),data);
const read=name=>fs.readFileSync(path.join(tmp,name),'utf8');
function yosys(script){
  const p=cp.spawnSync(process.env.YOSYS||'yosys',['-p',script],{cwd:tmp,encoding:'utf8',maxBuffer:32<<20,timeout:120000});
  assert(!p.error,p.error?.message);
  assert.equal(p.status,0,p.stdout?.slice(-2500)+p.stderr?.slice(-2500));
  return p.stdout;
}
const prove='sat -verify -seq 2 -prove-skip 1', prep='prep -top raptor_core -flatten; opt';
const mapped='read_json mapped.json; delete =A:blackbox; read_verilog -defer +/ice40/cells_sim.v';
const bits=(x,w)=>BigInt.asUintN(w,BigInt(x));
function modelSat(prefix,name){
  const report=yosys(prefix+'; read_verilog reference.v; prep -top verify -flatten; opt; '+prove+' -prove same 1 -show-inputs');
  assert.match(report,/SAT proof finished - no model found: SUCCESS/,name);
}
function verifyVM(source,design,prefix){
  const f=R.compile(source,{identities:false}),{inputs}=design;
  let seed=123456789n;
  const rng=()=>{seed=bits(seed*6364136223846793005n+1n,128);return seed;};
  const decode=(x,p)=>p.signed?BigInt.asIntN(p.bits,x):BigInt.asUintN(p.bits,x);
  const maxes=inputs.map(p=>(1n<<BigInt(p.bits-Number(p.signed)))-1n);
  const mins=inputs.map(p=>p.signed?-1n<<BigInt(p.bits-1):0n);
  const vectors=[mins,maxes,inputs.map(()=>0n),inputs.map(()=>1n),
    inputs.map(p=>p.signed?-1n:255n),inputs.map((p,i)=>i%2?maxes[i]:mins[i]),
    ...Array.from({length:6},()=>inputs.map(p=>decode(rng(),p)))];
  const commands=[prefix,prep];
  for(const args of vectors){
    const v=VM.execute(f,args);assert(v.ok,String(v.message));
    assert.equal(design.signed?BigInt.asIntN(design.bits,v.value):BigInt.asUintN(design.bits,v.value),v.value);
    const sets=inputs.map((p,i)=>'-set-at 1 '+p.port+' '+p.bits+"'d"+bits(args[i],p.bits));
    commands.push(prove+' '+sets.join(' ')+' -prove result '+design.bits+"'d"+bits(v.value,design.bits));
  }
  const log=yosys(commands.join('; '));
  assert.equal(log.match(/SAT proof finished - no model found: SUCCESS/g)?.length,vectors.length);
  return vectors.length;
}
const tests=[
  {
    name:'signed_rem',
    source:'def f(x: i16):\n    return x % 256',
    expression:'$signed(x0) % 16\'sd256',
    width:9,mapped:true,
  },
  {
    name:'mixed_product',
    source:'def f(x: i16, y: u8):\n    return x*y+x-y',
    expression:'$signed(x0)*$signed({1\'b0,x1})+$signed(x0)-$signed({1\'b0,x1})',
    width:25,
  },
  {
    name:'empty_affine',
    source:'def f(x: i16):\n    a=x\n    for i in range(9, 2):\n        a = -3*a + x\n    return a',
    expression:'$signed(x0)',width:16,mapped:true,
  },
  {
    name:'octic_fold',
    source:'def f(x: i16):\n    a=0\n    for i in range(-10,11):\n        a += x*i*i*i*i*i*i*i*i\n    return a',
    // Compute a reference coefficient by direct summation, independent of
    // the compiler's telescoping recurrence (Verilog constant function).
    pre:'function automatic [63:0] coeff; integer i; reg signed [63:0] j; begin coeff=0; for(i=-10;i<=10;i=i+1) begin j=i; coeff=coeff+j*j*j*j*j*j*j*j; end end endfunction\n',
    expression:'$signed(x0)*$signed(coeff())',width:45,
  },
  {
    name:'affine_scale',
    source:'def f(x: i16, y: i16):\n    a=x\n    for i in range(8):\n        a = -2*a + y\n    return a',
    pre:"function automatic signed [31:0] refScale;integer i;begin refScale=1;for(i=0;i<8;i=i+1)refScale=-2*refScale;end endfunction\n"+
      "function automatic signed [31:0] refOffset;integer i;begin refOffset=0;for(i=0;i<8;i=i+1)refOffset=-2*refOffset+1;end endfunction\n"+
      "wire signed [23:0] p = $signed(x0)*refScale();wire signed [22:0] q = $signed(x1)*refOffset();\n",
    expression:'p+q',width:25,
  },
  {
    name:'subtract_fold',
    source:'def f(x: i16, y: u16):\n    a = y\n    for i in range(-2, 5):\n        a -= x*i\n    return a',
    expression:'$signed({1\'b0,x1})-$signed(x0)*32\'sd7',width:20,
  },
  {
    name:'wide_port',
    source:'def f(x: i128):\n    return x % 65536',expression:'$signed(x0) % 128\'sd65536',width:17,mapped:true,
  },
  {
    name:'truncated_square',
    source:'def f(x: i16):\n    return (x*x) % 65536',
    expression:'$signed(x0)*$signed(x0)',width:16,
  },
  {
    name:'same_factor',
    source:'def f(x: i16):\n    a=x\n    for i in range(40):\n        a = 2*a+x\n    return a',
    expression:"($signed(x0) <<< 41)-$signed(x0)",width:57,mapped:true,
  },
  {
    name:'unsigned_split',
    source:'def f(x: u16):\n    a=x\n    for i in range(40):\n        a = 2*a+x\n    return a',
    expression:'(x0 << 41)-x0',width:57,mapped:true,
  },
  {
    name:'negative_split',
    source:'def f(x: u16):\n    return (-x)*2199023255551',
    expression:"(-$signed({1'b0,x0}) <<< 41)+$signed({1'b0,x0})",width:58,mapped:true,
  },
];
function designCase(t){
  const design=compile(t.source);assert.equal(design.backend,'ring-polynomial',t.name);assert.equal(design.bits,t.width,t.name);
  const {code,...receipt}=design;
  write('source.rap',t.source+'\n');write('core.v',code);
  const output=path.join(tmp,'out.v');
  const cli=JSON.parse(cp.execFileSync('python3',[path.join(root,'raptor'),'emit-rtl',path.join(tmp,'source.rap'),'-o',output]));
  assert.deepEqual(cli,JSON.parse(JSON.stringify(receipt)));
  assert.equal(fs.readFileSync(output,'utf8'),code);fs.unlinkSync(output);
  const ports=design.inputs.map(x=>'input wire ['+(x.bits-1)+':0] '+x.port);
  const args=design.inputs.map(x=>x.port);
  const vwidth='['+(design.bits-1)+':0]';
  write('reference.v','module verify(input wire clk, '+ports.join(', ')+',output wire same);\n'+
    'wire '+vwidth+' actual;reg '+vwidth+' expected;\n'+
    'raptor_core impl(clk,'+args.join(',')+',actual);\n'+(t.pre||'')+
    'always @(posedge clk) expected <= '+t.expression+';\nassign same = (actual == expected);\nendmodule\n');
  modelSat('read_verilog core.v',t.name);
  const vs=verifyVM(t.source,design,'read_verilog core.v');
  yosys('read_verilog core.v; synth_ice40 -dsp -top raptor_core -json mapped.json; check -assert');
  const cells={};for(const c of Object.values(JSON.parse(read('mapped.json')).modules.raptor_core.cells))
    cells[c.type]=(cells[c.type]||0)+1;
  // Reprove full-domain equivalence after mapping on tractable designs.
  if(t.mapped)modelSat(mapped,t.name+' mapped');
  const ms=verifyVM(t.source,design,mapped);
  console.log(JSON.stringify({name:t.name,bits:design.bits,rtlFullDomainSAT:true,mappedFullDomainSAT:!!t.mapped,
    rtlVMChecks:vs,mappedVMChecks:ms,cells,stats:design.stats,ranges:design.ranges,constantPlans:design.constantPlans}));
}
try{
  for(let start=-7;start<=7;start++)for(let n=0;n<25;n++){
    const got=ring.moments(BigInt(start),BigInt(n),8);
    const want=Array(9).fill(0n);
    for(let i=start;i<start+n;i++)for(let d=0;d<want.length;d++)want[d]+=BigInt(i)**BigInt(d);
    assert.deepEqual(got,want);
  }
  for(let a=-5;a<=5;a++)for(let n=0;n<100;n++){
    let A=1n,B=0n;
    for(let i=0;i<n;i++){A*=BigInt(a);B=BigInt(a)*B+1n;}
    assert.deepEqual(ring.affinePower(BigInt(a),BigInt(n)),[A,B]);
  }
  for(let width=1;width<=16;width++)for(let c=-100;c<=100;c++){
    const got=ring.signedDigits(BigInt(c),width);
    const q=got.reduce((s,d)=>s+BigInt(d.sign)*(1n<<BigInt(d.shift)),0n);
    assert.equal(bits(q,width),bits(c,width));
    assert(got.every((d,i)=>Math.abs(d.sign)===1&&d.shift<width&&(!i||got[i-1].shift+1<d.shift)));
  }
  console.log('PASS 375 power-sum tables (3,375 moments), 1,100 affine cases, 3,216 signed-digit certificates');
  const invalid=[
    'def f(x: i16):\n    require x < 100\n    return x',
    'def f(x: i16):\n    return x % 7',
    'def f(x: i16):\n    return (x % 256)+1',
    'def f(x: i16):\n    print(x)\n    return x',
    'def f(x: i128):\n    return x*x',
    'def f(x: i16):\n    a=x\n    for i in range(4):\n        a=a*a\n    return a',
    'def f(x: i16):\n    a=x\n    for i in range(4):\n        a=2*a+i\n    return a',
    'def f(x: i16):\n    a=x\n    b=0\n    for i in range(4):\n        a+=i\n        b+=a\n    return a+b',
    'def f(x: i16):\n    a=0\n    for i in range(4):\n        a+=x*i*i*i*i*i*i*i*i*i\n    return a',
    'def f(x: i16):\n    a=x\n    for i in range(4):\n        a=x*a\n    return a',
  ];
  for(const s of invalid)assert.throws(()=>compile(s),undefined,s);
  console.log('PASS',invalid.length,'negative admission cases');
  const selected=tests.filter(t=>!process.env.RAPTOR_RTL_CASE||t.name===process.env.RAPTOR_RTL_CASE);
  assert(selected.length,'Unknown RAPTOR_RTL_CASE');
  for(const t of selected)designCase(t);
}finally{fs.rmSync(tmp,{recursive:true,force:true});}
