"""Pipelined FPGA implementation of the certified phase formula."""


def render(spec, inputs):
    count, seed = spec['count'], 1-spec['count']
    base = spec['seed_base']
    period, prefix, stride = spec['period'], spec['prefix'], spec['stride']
    a,b = spec['signed_bits']
    coefficients = spec['coefficients']
    bits = max(1,(len(coefficients)-1).bit_length())
    qbits = max(1,(int(inputs[count]['hi'])//period).bit_length())
    guards = []
    for i,p in enumerate(inputs):
        if int(p['lo']):
            guards.append(f"arg{i} < 64'd{p['lo']}")
        guards.append(f"arg{i} > 64'd{p['hi']}")
    table = []
    for idx,(x,y) in enumerate(coefficients):
        entry = ((x % (1<<a)) << b) | (y % (1<<b))
        table.append(f"            {bits}'d{idx}: coeff <= {a+b}'h{entry:x};")
    return f"""// Three registered stages. Accept one job on each valid clock.
module raptor_phase(
    input wire clk, reset, start, output wire ready,
    input wire [63:0] arg0, arg1, output reg [63:0] result,
    output reg done, error
);
    assign ready = !reset;
    wire invalid = {' || '.join(guards)};
    wire [63:0] n = arg{count};
    wire [63:0] key = n < 64'd{prefix} ? n : 64'd{prefix} + n % 64'd{period};
    wire [63:0] row = key * 64'd{stride} + (arg{seed} - 64'd{base});
    reg [{bits-1}:0] addr;
    reg [{qbits-1}:0] q1, q2;
    reg v1, v2, e1, e2;
    reg [{a+b-1}:0] coeff;
    wire signed [{a-1}:0] initial_term = coeff[{a+b-1}:{b}];
    wire signed [{b-1}:0] gain = coeff[{b-1}:0];
    wire signed [{qbits}:0] laps = {{1'b0,q2}};
    wire signed [63:0] total = initial_term + gain * laps;
    always @(posedge clk) begin
        addr <= row[{bits-1}:0];
        q1 <= n / 64'd{period};
        q2 <= q1;
        case(addr)
{chr(10).join(table)}
            default: coeff <= 0;
        endcase
        e1 <= invalid;
        e2 <= e1;
        if (reset) begin
            v1 <= 0; v2 <= 0;
            done <= 0; result <= 0; error <= 0;
        end else begin
            v1 <= start;
            v2 <= v1;
            done <= v2;
            error <= v2 && e2;
            result <= v2 && !e2 ? total : 0;
        end
    end
endmodule
"""
