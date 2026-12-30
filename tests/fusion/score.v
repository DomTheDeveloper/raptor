module verify_score(input wire clk, input wire [7:0] x, output wire same);
    wire [15:0] got;
    raptor_core dut(clk,x,got);
    reg [15:0] expected;
    always @(posedge clk) expected <= 10000*x*x + 49995000;
    assign same = got == expected;
endmodule
