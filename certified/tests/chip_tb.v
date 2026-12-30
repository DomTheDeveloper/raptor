// End-to-end simulation of the actual self-contained raptor chip output.
// Compare every instruction fetch with the separately assembled boot image.
module chip_tb;
    reg clk = 0, reset = 1, start = 0;
    reg [63:0] arg0 = 0, arg1 = 0;
    wire [63:0] result;
    wire ready, done, error;
    raptor_chip dut(.*);
    always #5 clk = ~clk;

    reg [31:0] rom [0:`WORDS-1];
    reg [63:0] a, b, expected, next_seed, left, right;
    reg bad, trace_calls, checking = 0;
    integer issued, retired, fetched, cycles, longest = 0, jobs = 0;
    integer file, fields;
    `define CPU dut.core.cpu

    // Observe operands at issue and data at retirement, including the
    // dependence from chain into the second rotor and both rotors into ADD.
    task check_call(input [6:0] id, input [63:0] x, y);
        if (`CPU.f7 !== id || `CPU.a !== x || `CPU.b !== y)
            $fatal(1, "job %0d call %0d expected %d(%d,%d), got %d(%d,%d)",
                   jobs, issued, id, x, y, `CPU.f7, `CPU.a, `CPU.b);
    endtask

    always @(posedge clk) if (checking) begin
        if (`CPU.state == `CPU.EXEC) begin
            if (fetched >= `WORDS || `CPU.pc !== 4*fetched || `CPU.insn !== rom[fetched])
                $fatal(1, "boot mismatch at word %0d", fetched);
            fetched = fetched + 1;
        end
        if (`CPU.request && `CPU.ready) begin
            if (issued != retired) $fatal(1, "overlapping requests");
            if (trace_calls && !bad) case (issued)
                0: check_call(0, a, b);
                1: check_call(1, a, b);
                2: check_call(1, a, next_seed);
                3: check_call(2, left, right);
                default: $fatal(1, "unexpected issue");
            endcase
            issued = issued + 1;
        end
        if (`CPU.accept && `CPU.reply) begin
            if (issued != retired+1 || `CPU.reply_rd !== `CPU.rd)
                $fatal(1, "unexpected reply");
            if (`CPU.error && `CPU.write_reply !== 0) $fatal(1, "write on fault");
            if (trace_calls && !bad) begin
                if (`CPU.write_reply !== 1 || `CPU.reply_data !==
                    (retired==0 ? next_seed : retired==1 ? left : retired==2 ? right : expected))
                    $fatal(1, "job %0d bad reply for call %0d", jobs, retired);
            end
            retired = retired + 1;
        end
    end

    task run_job;
        begin
            if (ready !== 1) $fatal(1, "not ready");
            issued = 0; retired = 0; fetched = 0; cycles = 0;
            arg0 = a; arg1 = b; start = 1;
            @(negedge clk);
            checking = 1;
            // Leave start high for another cycle and poison the input bus.
            arg0 = 'x; arg1 = 'x;
            while (done !== 1) begin
                if (ready !== 0 || done !== 0 || cycles > 10000)
                    $fatal(1, "job %0d failed to complete normally", jobs);
                @(negedge clk);
                start = 0;
                cycles = cycles + 1;
            end
            checking = 0;
            if (cycles > longest) longest = cycles;
            if (ready !== 1 || error !== bad || result !== expected)
                $fatal(1, "job %0d (%d,%d) expected %h/%b got %h/%b",
                       jobs, a, b, expected, bad, result, error);
            if (issued != retired || (!bad && (retired != `CALLS || fetched != `WORDS)))
                $fatal(1, "incomplete schedule");
            jobs = jobs + 1;
            // Alternate immediate restart with a wait to verify held outputs.
            if (jobs % 2 == 0) repeat (3) begin
                @(negedge clk);
                if (done !== 0 || ready !== 1 || error !== bad || result !== expected)
                    $fatal(1, "unstable completion");
            end
        end
    endtask

    initial begin
        $readmemh("boot.hex", rom);
        trace_calls = $test$plusargs("trace_calls");
        file = $fopen("vectors.txt", "r");
        if (!file) $fatal(1, "missing vectors");
        repeat (2) @(negedge clk);
        reset = 0; start = 1; arg0 = 17; arg1 = 5;
        @(negedge clk);
        start = 0;
        // Cancel immediately after the first custom unit accepts a request.
        cycles = 0;
        while ((`CPU.request && `CPU.ready) !== 1) begin
            @(negedge clk);
            cycles = cycles + 1;
            if (cycles > 10000) $fatal(1, "no custom request");
        end
        @(posedge clk); @(negedge clk);
        reset = 1;
        @(negedge clk);
        if ({ready, done, error, result} !== 0) $fatal(1, "reset");
        reset = 0;
        repeat (2) begin
            @(negedge clk);
            if (ready !== 1 || {done, error, result} !== 0) $fatal(1, "stale response");
        end
        while (!$feof(file)) begin
            fields = $fscanf(file,"%h %h %h %h %h %h %h\n",
                             a, b, expected, bad, next_seed, left, right);
            if (fields != 7) $fatal(1, "malformed vector %0d", jobs);
            run_job();
        end
        $display("PASS %0d jobs, max %0d cycles", jobs, longest);
        $finish;
    end
endmodule
