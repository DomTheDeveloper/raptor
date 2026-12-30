'use strict';
// Keep the exhaustive byte ROM for unary u8. Wider and multi-port
// functions use structural RTL. Neither path samples the input domain.
const R=require('./engine'),fs=require('node:fs');
function compile(src) {
  const program=R.compile(src,{identities:false});
  if(program.length!==1)throw Error('Expected one total function');
  const f=program[0],p=f.params[0];
  if(f.params.length!==1||p.declaration!=='u8'){
    try {return require('./polyrtl')(f);}
    catch {return require('./ringrtl')(f);}
  }
  if(p.domain?.[0]!==0n||p.domain[1]!==255n||p.nonzero)
    throw Error('Expected one total function with one u8 input');
  const result=require('./freeze').evaluate(f,Array.from({length:256},(_,i)=>[BigInt(i)]),20000000);
  if(!result)throw Error('Expected a pure scalar function within the exact evaluation budget');
  const {values,steps}=result;
  if(values.some(v=>v<0n||v>=(1n<<64n)))throw Error('ROM results must fit unsigned 64 bits');
  const bits=Math.max(...values.map(x=>x.toString(2).length));
  const rows=values.map((v,i)=>"          8'd"+i+": result <= "+bits+"'d"+v+";").join('\n');
  const code=`// Generated from 256 checked evaluations. One output per rising edge.
module raptor_core(input wire clk, input wire [7:0] x, output reg [${bits-1}:0] result);
    always @(posedge clk) begin
        case (x)
${rows}
        endcase
    end
endmodule
`;
  return {code,bits,steps,entries:values.length};
}
module.exports=compile;
if(require.main===module){
  try{
    const {code,...receipt}=compile(fs.readFileSync(process.argv[2],'utf8'));
    fs.writeFileSync(process.argv[3],code,{flag:'wx'});
    console.log(JSON.stringify(receipt));
  }catch(e){console.error(e.diagnostic?.message||e.message||String(e));process.exitCode=1}
}
