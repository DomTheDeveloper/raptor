// Use the same external protocol, inputs and clock boundaries for both targets.
module circuit_tb;
    reg clk = 0, reset = 1, start = 0;
    reg [63:0] arg0 = 0, arg1 = 0;
    wire [63:0] result;
    wire ready, done, error;
    `DUT dut(.*);
    always #5 clk = ~clk;
    reg [63:0] a, b, expected, seed, left, right;
    reg bad;
    integer jobs = 0, cycles, longest = 0, file, fields;

`ifdef TRACE
    // Scout and Flight. Check actual simultaneous requests and forwarding,
    // including cases where one response must be held longer than the other.
    reg checking = 0, forwarded;
    always @(posedge clk) if (checking) begin
        if ((dut.v0_request && dut.v0_ready) !== (dut.accept && !bad) ||
            (dut.v1_request && dut.v1_ready) !== (dut.accept && !bad))
            $fatal(1, "expected parallel launch or guard at job %0d", jobs);
        if ((dut.v2_request && dut.v2_ready) !== (dut.v0_valid && !forwarded))
            $fatal(1, "bad forwarding time at job %0d", jobs);
        if (dut.v2_request && dut.v2_ready) begin
            if (dut.node_v2.req_rs2 !== seed || dut.node_v2.req_rs1 !== a)
                $fatal(1, "bad forwarded operands");
            forwarded <= 1;
        end
        if (dut.finish && !bad &&
            (!forwarded || {dut.v0,dut.v1,dut.v2} !== {seed,left,right}))
            $fatal(1, "lost graph response");
    end
`endif

    task cancel(input integer delay);
        begin
            start = 1; arg0 = delay ? 64'd1000000000000 : 17; arg1 = 5;
            @(negedge clk);
            start = 0;
            repeat (delay) @(negedge clk);
            reset = 1;
            @(negedge clk);
            if ({ready,done,error,result} !== 0) $fatal(1, "reset");
            reset = 0;
            repeat (2) begin
                @(negedge clk);
                if (ready !== 1 || {done,error,result} !== 0) $fatal(1, "stale result");
            end
        end
    endtask

    initial begin
        file = $fopen("vectors.txt", "r");
        if (!file) $fatal(1, "missing vectors");
        repeat (2) @(negedge clk);
        reset = 0;
        cancel(0);
`ifdef TRACE
        cancel(24); // A dependent graph is now running with its producers held.
        // Corrupt the chain's fixed instruction for one request. Its fault
        // must survive forwarding and suppress the otherwise nonzero sum.
        force dut.node_v0.req_insn = 32'd0;
        start = 1; arg0 = 17; arg1 = 5;
        @(negedge clk);
        start = 0;
        release dut.node_v0.req_insn;
        cycles = 0;
        while (done !== 1 && cycles < 100) begin
            @(negedge clk);
            cycles = cycles + 1;
        end
        if ({ready,done,error,result} !== {3'b111,64'd0}) $fatal(1, "lost producer fault");
`endif
        while (!$feof(file)) begin
            fields = $fscanf(file,"%h %h %h %h %h %h %h\n",a,b,expected,bad,seed,left,right);
            if (fields != 7) $fatal(1, "malformed vector");
            if (ready !== 1) $fatal(1, "not ready");
`ifdef TRACE
            checking = 1; forwarded = 0;
`endif
            arg0 = a; arg1 = b; start = 1;
            @(negedge clk);
            arg0 = 'x; arg1 = 'x; // poison the bus and leave start high while busy
            cycles = 0;
            while (done !== 1) begin
                if (ready !== 0 || done !== 0 || cycles > 10000)
                    $fatal(1, "job %0d busy protocol", jobs);
                @(negedge clk);
                start = 0;
                cycles = cycles + 1;
            end
`ifdef TRACE
            checking = 0;
`endif
            if (cycles == 0 || ready !== 1 || error !== bad || result !== expected)
                $fatal(1, "job %0d (%d,%d) expected %h/%b got %h/%b",
                       jobs, a, b, expected, bad, result, error);
            if (!bad && cycles > longest) longest = cycles;
            jobs = jobs + 1;
            if (jobs % 2 == 0) repeat (2) begin
                @(negedge clk);
                if (done !== 0 || ready !== 1 || error !== bad || result !== expected)
                    $fatal(1, "unstable completion");
            end
        end
        $display("PASS %0d jobs, max %0d cycles", jobs, longest);
        $finish;
    end
endmodule
