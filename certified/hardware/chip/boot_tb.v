// Stand-in for a generated dispatcher. Three operations with delayed replies.
module raptor_orbit_sum(
    input wire clk, reset, req_valid, resp_ready,
    input wire [31:0] req_insn,
    input wire [63:0] req_rs1, req_rs2,
    output wire req_ready, resp_valid, resp_write,
    output reg resp_error,
    output reg [4:0] resp_rd,
    output reg [63:0] resp_data
);
    reg [2:0] delay;
    assign req_ready = delay == 0;
    assign resp_valid = delay == 1;
    assign resp_write = resp_valid && resp_ready && !resp_error && resp_rd != 0;

    always @(posedge clk) begin
        if (reset) delay <= 0;
        else if (req_valid && req_ready) begin
            delay <= 4;
            resp_rd <= req_insn[11:7];
            resp_error <= req_rs1 == 64'd777;
            case (req_insn[31:25])
                0: resp_data <= req_rs1 + req_rs2;
                1: resp_data <= req_rs1 - req_rs2;
                127: resp_data <= req_rs1 ^ req_rs2;
                default: $fatal(1, "unknown funct7");
            endcase
        end else if (delay > 1 || (resp_valid && resp_ready)) delay <= delay - 1;
    end
endmodule

module boot_tb;
    reg clk = 0, reset = 1, start = 0;
    reg [63:0] arg0 = 0, arg1 = 0;
    wire [63:0] result;
    wire ready, done, error;
    raptor_chip dut(.*);
    always #5 clk = ~clk;
    initial #1000000 $fatal(1, "timeout");

    task run_job(input [63:0] a, b, expected, input bad);
        begin
            if (ready !== 1) $fatal(1, "expected ready");
            arg0 = a; arg1 = b; start = 1;
            @(negedge clk);
            if (ready !== 0 || done !== 0) $fatal(1, "start");
            // A second start while busy must be ignored. Poison both inputs.
            arg0 = 'x; arg1 = 'x;
            @(negedge clk);
            start = 0;
            while (done !== 1) @(negedge clk);
            if (ready !== 1 || result !== expected || error !== bad)
                $fatal(1, "expected %h/%b, got %h/%b",expected,bad,result,error);
            repeat (3) begin
                @(negedge clk);
                if (done !== 0 || result !== expected || error !== bad)
                    $fatal(1, "unstable completion");
            end
        end
    endtask

    initial begin
        repeat (2) @(negedge clk);
        reset = 0; start = 1;
        @(negedge clk);
        start = 0;
        wait (dut.cpu.request && dut.cpu.ready);
        @(posedge clk);
        @(negedge clk);
        reset = 1;
        @(negedge clk);
        if (done !== 0 || ready !== 0) $fatal(1, "reset");
        reset = 0;
        @(negedge clk);
        `include "jobs.vh"
        $display("PASS boot ROM and chip interface");
        $finish;
    end
endmodule
