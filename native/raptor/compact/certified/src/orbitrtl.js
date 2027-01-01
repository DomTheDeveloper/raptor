'use strict';
// Generate a single-issue RV64 custom-0 unit. The compiler verifies the
// source ranges. All additions here are modulo 2^64, including packed
// constants, so large cancelling intermediate sums are harmless.
const bits=x=>BigInt(x).toString(2).length;
const word=x=>BigInt.asIntN(64,x);
const signedBits=x=>x===0n||x===-1n ? 1 : 1+bits(x<0n?~x:x);
function check(ok){
  if(!ok)throw Error('Expected 1..4096 closed orbit states, signed 64-bit weights and a nonnegative i64 count limit');
}
function number(x){
  check(typeof x==='bigint'||Number.isSafeInteger(x)||typeof x==='string'&&/^-?\d{1,19}$/.test(x));
  const n=BigInt(x);
  check(word(n)===n);
  return n;
}

// At each cycle vertex store minus its prefix as the potential. Extend it
// backwards over each incoming tree by adding edge weights. For a walk
// shorter than the depth, the sum telescopes to potential(x)-potential(y).
// Otherwise add whole periods and a prefix starting at the entry offset.
function tables(next,weight){
  const rows=[],prefix=[],mark=Array(next.length).fill(-1);
  for(let s=0;s<next.length;s++){
    const path=[];
    let x=s;
    while(!rows[x]&&mark[x]<0){
      mark[x]=path.length;
      path.push(x);
      x=next[x];
    }
    if(!rows[x]){
      const cycle=path.splice(mark[x]),period=cycle.length,base=prefix.length;
      let sum=0n;
      for(let i=0;i<2*period;i++){
        prefix.push(sum);
        sum=word(sum+weight[cycle[i%period]]);
      }
      cycle.forEach((v,i)=>{
        rows[v]={depth:0,period,base:base+i,gain:prefix[base+period],bias:word(-prefix[base+i])};
      });
    }
    for(const v of path.reverse()){
      const r=rows[next[v]];
      rows[v]={...r,depth:r.depth+1,bias:word(r.bias+weight[v])};
    }
  }
  return {rows,prefix};
}

function rom(name,width,values,stride=values.length){
  // Sparse holes at the end of each power-of-two stride are unreachable.
  // Keep unrelated initializers in separate processes. Some synthesizers
  // perform quadratic dependency analysis inside a single initial block.
  const lines=[`    reg [${width-1}:0] ${name} [0:${stride-1}];`];
  values.forEach((v,i)=>{
    const h=BigInt.asUintN(width,BigInt(v)).toString(16);
    lines.push(`    initial ${name}[${i}] = ${width}'h${h};`);
  });
  return lines.join('\n');
}

module.exports=function orbitRTL({next,weight,limit,result}){
  check(Array.isArray(next)&&next.length>0&&next.length<=4096&&Array.isArray(weight)&&weight.length===next.length);
  limit=number(limit);
  check(limit>=0n);
  weight=Array.from(weight,number);
  for(const [i,x] of next.entries()){
    check(Number.isInteger(x)&&x>=0&&x<next.length);
    if(result==='state'&&weight[i]!==BigInt(x-i))throw Error('State-return orbit requires successor minus state weights');
  }
  const {rows,prefix}=tables(next,weight);
  const depth=Math.max(...rows.map(r=>r.depth));
  const S=bits(next.length-1),D=bits(depth),P=bits(Math.max(...rows.map(r=>r.period)));
  const A=bits(prefix.length-1),G=Math.max(...rows.map(r=>signedBits(r.gain)));
  const B=Math.max(...rows.map(r=>signedBits(r.bias))),F=Math.max(...prefix.map(signedBits));
  const M=D+P+A+G+B, digits=Math.ceil(bits(limit)/2),C=2*digits,L=bits(digits);
  const meta=rows.map(r=>[[D,r.depth],[P,r.period],[A,r.base],[G,r.gain],[B,r.bias]]
    .reduce((v,[w,x])=>(v<<BigInt(w))|BigInt.asUintN(w,BigInt(x)),0n));
  // Only n < depth uses the jump table. Level i skips 2^i edges.
  const levels=bits(Math.max(0,depth-1)),K=bits(levels-1),jumps=[];
  let to=next;
  for(let k=0;k<levels;k++){
    to.forEach((v,i)=>{jumps[(k<<S)+i]=v});
    to=to.map(v=>to[v]);
  }
  const ext=(x,w,W=64,signed=false)=>w===W?x:`{{${W-w}{${signed?x+'['+(w-1)+']':"1'b0"}}}, ${x}}`;
  const initial=result==='state'?"bad ? 64'd0 : seed":"64'd0";
  return `// Raptor orbit.sum rd, rs1=count, rs2=seed. One specialized graph per unit.
// .insn r 0x0b, 0, 0, rd, rs1, rs2    (custom-0, funct3=0, funct7=0)
// ${next.length} states, ${depth} maximum tail, ${digits} radix-4 digits.
// Rising-edge ready/valid transfers. Synchronous reset cancels in-flight work.
// Fault responses suppress writeback, as does rd=x0. Data holds until accepted.
module raptor_orbit_sum(
    input wire clk, input wire reset,
    input wire req_valid, output wire req_ready, input wire [31:0] req_insn,
    input wire [63:0] req_rs1, input wire [63:0] req_rs2,
    output wire resp_valid, input wire resp_ready, output reg [4:0] resp_rd,
    output reg [63:0] resp_data, output reg resp_error, output wire resp_write
);
    localparam IDLE=3'd0, PREP=3'd1, SHORT=3'd2, DIFF=3'd3,
               DIVIDE=3'd4, CYCLE=3'd5, FINISH=3'd6, REPLY=3'd7;
    reg [2:0] phase;
    assign req_ready = !reset && phase == IDLE;
    assign resp_valid = !reset && phase == REPLY;
    assign resp_write = resp_valid && resp_ready && !resp_error && resp_rd != 0;
    wire [63:0] count = req_insn[19:15] == 0 ? 64'd0 : req_rs1;
    wire [63:0] seed = req_insn[24:20] == 0 ? 64'd0 : req_rs2;
    wire bad = (req_insn & 32'hfe00707f) != 32'h0000000b ||
               count > 64'd${limit} || seed >= 64'd${next.length};

    // Metadata packed as depth, period, cycle offset, signed gain and bias.
${rom('meta',M,meta)}
${rom('jump',S,jumps,levels<<S)}
${rom('prefix',F,prefix)}

    reg [${M-1}:0] row;
    reg [${S-1}:0] vertex, successor;
    reg [${F-1}:0] partial_sum;
    reg [${K-1}:0] level;
    reg [${C-1}:0] left;
    reg [${L-1}:0] digits;
    reg [${P-1}:0] remainder;
    reg [63:0] bias, total;
    wire [${D-1}:0] depth;
    wire [${P-1}:0] period;
    wire [${A-1}:0] base;
    wire [${G-1}:0] gain_bits;
    wire [${B-1}:0] bias_bits;
    assign {depth, period, base, gain_bits, bias_bits} = row;
    wire [63:0] gain = ${ext('gain_bits',G,64,true)};
    wire [63:0] potential = ${ext('bias_bits',B,64,true)};
    wire [63:0] tail = ${ext('depth',D)};
    wire [63:0] residual = ${ext('left',C)} - tail;
    wire [${S-1}:0] address = phase == IDLE ? seed[${S-1}:0] : (left[0] ? successor : vertex);
    wire [${K-1}:0] next_level = phase == IDLE ? 0 : level + 1'b1;

    // Three independent synchronous ROM ports. During a short walk the
    // selected vertex immediately addresses the following jump and metadata.
    always @(posedge clk) begin
        if ((phase == IDLE && req_valid && !bad) || phase == SHORT)
            row <= meta[address];
        if ((phase == IDLE && req_valid && !bad) || (phase == SHORT && left > 1))
            successor <= jump[{next_level, address}];
        if (phase == CYCLE)
            partial_sum <= prefix[base + ${ext('remainder',P,A)}];
    end

    // After each digit, total = gain * floor(consumed / period) mod 2^64.
    // The next quotient digit is at most 3 since remainder < period.
    wire [${P+1}:0] trial = {remainder, left[${C-1}:${C-2}]};
    wire [${P+1}:0] p1 = {2'b0, period};
    wire [${P+1}:0] p2 = p1 << 1;
    wire [${P+1}:0] p3 = p2 + p1;
    wire [${P+1}:0] reduced = trial >= p3 ? trial - p3 :
                           trial >= p2 ? trial - p2 : trial >= p1 ? trial - p1 : trial;
    wire [63:0] contribution = trial >= p3 ? (gain << 1) + gain :
                               trial >= p2 ? gain << 1 : trial >= p1 ? gain : 64'd0;

    always @(posedge clk) begin
        if (reset) begin
            phase <= IDLE;
            resp_data <= 0;
            resp_rd <= 0;
            resp_error <= 0;
        end else case (phase)
            IDLE: if (req_valid) begin
                resp_rd <= req_insn[11:7];
                resp_error <= bad;
                resp_data <= ${initial};
                vertex <= seed[${S-1}:0];
                level <= 0;
                left <= count[${C-1}:0];
                phase <= bad || count == 0 ? REPLY : PREP;
            end
            PREP: begin
                bias <= resp_data + potential;
                if (${ext('left',C)} < tail)
                    phase <= SHORT;
                else begin
                    left <= residual[${C-1}:0];
                    digits <= ${L}'d${digits};
                    remainder <= 0;
                    total <= 0;
                    phase <= residual == 0 ? CYCLE : DIVIDE;
                end
            end
            SHORT: begin
                vertex <= address;
                left <= left >> 1;
                level <= next_level;
                if (left == 1) phase <= DIFF;
            end
            DIFF: begin
                resp_data <= bias - potential;
                phase <= REPLY;
            end
            DIVIDE: begin
                left <= left << 2;
                remainder <= reduced[${P-1}:0];
                total <= (total << 2) + contribution;
                digits <= digits - 1'b1;
                if (digits == 1) phase <= CYCLE;
            end
            CYCLE: begin
                resp_data <= bias + total;
                phase <= FINISH;
            end
            FINISH: begin
                resp_data <= resp_data + ${ext('partial_sum',F,64,true)};
                phase <= REPLY;
            end
            REPLY: if (resp_ready) phase <= IDLE;
        endcase
    end
endmodule
`;
};
