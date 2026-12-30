// Compute the three reference coefficients by iteration at elaboration
// time, independent of the compiler's closed sums and width selection.
module verify(input wire clk, input wire [31:0] a, input wire [15:0] b,
              input wire [7:0] c, output wire same);
    function [63:0] moment;
        input integer degree;
        integer i;
        begin
            moment = 0;
            for (i = 0; i < 10000; i = i + 1)
                case (degree)
                    0: moment = moment + 1;
                    1: moment = moment + i;
                    2: moment = moment + i*i;
                endcase
        end
    endfunction
`ifdef PRODUCT
    wire [45:0] got;
    raptor_core dut(clk, a[15:0], b, got);
    wire [63:0] exact = (a[15:0] * b) * moment(0) + moment(1);
    reg [63:0] expected;
    always @(posedge clk) expected <= exact;
`elsif DOT16
    wire [15:0] got;
    raptor_core dut(clk, b, got);
    wire [63:0] exact = (b * b) * moment(0) + moment(1);
    reg [15:0] expected;
    always @(posedge clk) expected <= exact[15:0];
`else
    wire [31:0] got;
    raptor_core dut(clk, a, b, c, got);
    wire [63:0] exact = a * moment(0) + b * moment(1) + c * moment(2);
    reg [31:0] expected;
    always @(posedge clk) expected <= exact[31:0];
`endif
    assign same = got == expected;
endmodule
