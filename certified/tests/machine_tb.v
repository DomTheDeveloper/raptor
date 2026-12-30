// Drive at falling edges and check the three registered stages after the
// rising edge. No wait for done between requests, including rejected ones.
module machine_tb;
    reg clk = 0, reset, start;
    reg [63:0] arg0, arg1;
    wire [63:0] result;
    wire ready, done, error;
    raptor_phase dut(.*);
    always #5 clk = ~clk;

    reg [65:0] due, pending;
    reg [63:0] a, b, expected;
    reg bad;
    integer file, fields, cycles = 0, jobs = 0, retired = 0;

    task tick(input rst, valid, input [63:0] x, y, want, input fault);
        begin
            reset = rst; start = valid; arg0 = x; arg1 = y;
            @(posedge clk);
            if (ready !== !reset) $fatal(1, "cycle %0d unexpected ready", cycles);
            #1;
            if (reset) begin
                due = 0;
                pending = 0;
            end
            if ({done, error, result} !== due)
                $fatal(1, "cycle %0d after %0d jobs expected %h got %h",
                       cycles, jobs, due, {done, error, result});
            if (done) retired = retired + 1;
            due = pending;
            pending = valid && !reset ? {1'b1, fault, want} : 66'b0;
            cycles = cycles + 1;
            @(negedge clk);
        end
    endtask

    initial begin
        file = $fopen("vectors.txt", "r");
        if (!file) $fatal(1, "missing vectors");
        tick(1, 0, 'x, 'x, 0, 0);
        // Discard both occupied stages. A request coincident with reset
        // must also disappear, even when start stays high at restart.
        tick(0, 1, '1, '1, 0, 1);
        tick(0, 1, 0, 0, 0, 0);
        tick(1, 1, '1, '1, 0, 1);
        while (!$feof(file)) begin
            fields = $fscanf(file, "%h %h %h %h\n", a, b, expected, bad);
            if (fields != 4) $fatal(1, "bad vector %0d", jobs);
            if (jobs % 97 == 96) tick(0, 0, 'x, 'x, 0, 0);
            tick(0, 1, a, b, expected, bad);
            jobs = jobs + 1;
        end
        repeat (4) tick(0, 0, 'x, 'x, 0, 0);
        if (!jobs || retired != jobs) $fatal(1, "retired %0d / %0d", retired, jobs);
        $display("PASS %0d jobs", retired);
        $finish;
    end
endmodule
