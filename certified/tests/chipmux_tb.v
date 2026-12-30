// Present the next request throughout execution and response backpressure.
// Drive on falling edges and check the settled bus before each rising edge.
module chipmux_tb;
    reg clk=0, reset=1, req_valid=0, resp_ready=0;
    reg [31:0] req_insn;
    reg [63:0] req_rs1, req_rs2;
    wire req_ready, resp_valid, resp_error, resp_write;
    wire [4:0] resp_rd;
    wire [63:0] resp_data;
    raptor_orbit_sum dut(.*);
    always #5 clk = ~clk;

    integer file, fields, count=0, flushed=0, stalls=0;
    reg [63:0] want;
    reg fault;
    integer hold, cancel;

    task load_next;
        begin
            req_valid = !$feof(file);
            if (req_valid) begin
                fields = $fscanf(file,"%h %h %h %h %h %h %h\n",
                                 req_insn, req_rs1, req_rs2, want, fault, hold, cancel);
                if (fields != 7) $fatal(1, "malformed request %0d", count);
            end
        end
    endtask

    task flush;
        begin
            reset=1; resp_ready=1;
            #1;
            if ({req_ready,resp_valid,resp_write,resp_error} !== 0)
                $fatal(1, "transfer during reset");
            @(negedge clk);
            reset=0; resp_ready=0;
        end
    endtask

    task check_request(input [31:0] insn, input [63:0] expected,
                       input bad, input integer delay, abort_mode);
        integer waited;
        begin
            #1;
            if ({req_ready,resp_valid,resp_write,resp_error} !== 4'b1000)
                $fatal(1, "request %0d not accepted or stale response", count);
            @(negedge clk);
            count=count+1;
            load_next();
            resp_ready = delay == 0;
            waited=0;
            #1;
            while (resp_valid !== 1 && !(abort_mode==1 && waited==4)) begin
                if ({req_ready,resp_valid,resp_error,resp_write} !== 0 || waited>=40)
                    $fatal(1, "request %0d bad handshake or timeout", count);
                @(negedge clk);
                waited=waited+1;
            end
            if (abort_mode==1) begin
                if (waited!=4 || {req_ready,resp_valid,resp_error,resp_write} !== 0)
                    $fatal(1, "expected long-running operation");
            end else begin
                repeat (delay+1) begin
                    if ({req_ready,resp_valid,resp_rd,resp_data,resp_error,resp_write} !==
                        {1'b0,1'b1,insn[11:7],expected,bad,resp_ready && !bad && insn[11:7]!=0})
                        $fatal(1, "request %0d insn=%h got rd=%d data=%h error=%b write=%b expected %h/%b",
                               count,insn,resp_rd,resp_data,resp_error,resp_write,expected,bad);
                    if (delay>0) begin
                        @(negedge clk);
                        stalls=stalls+1;
                        delay=delay-1;
                        resp_ready = delay==0 && abort_mode==0;
                        #1;
                    end
                end
            end
            if (abort_mode!=0) begin
                flush();
                flushed=flushed+1;
            end else begin
                @(negedge clk);
                resp_ready=0;
            end
        end
    endtask

    initial begin
        file=$fopen("vectors.txt","r");
        if (!file) $fatal(1, "missing vectors");
        load_next();
        @(negedge clk);
        flush();
        while (req_valid) check_request(req_insn, want, fault, hold, cancel);
        resp_ready=1;
        repeat (45) begin
            @(negedge clk);
            if ({req_ready,resp_valid,resp_write,resp_error} !== 4'b1000)
                $fatal(1, "late or duplicate response");
        end
        $display("PASS %0d requests, %0d cancelled, %0d stalled response cycles", count, flushed, stalls);
        $finish;
    end
endmodule
