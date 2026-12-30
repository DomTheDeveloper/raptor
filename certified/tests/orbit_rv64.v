// Simulation harness only. A register file and an in-order RV64 instruction
// loop for ADDI, SLLI, custom-0 and EBREAK. All custom results retire through
// the unit's ready/valid port, including instructions with register aliases.
module orbit_tb;
    reg clk=0, reset=1, req_valid=0, resp_ready=0;
    reg [31:0] req_insn;
    reg [63:0] req_rs1, req_rs2;
    wire req_ready, resp_valid, resp_write, resp_error;
    wire [4:0] resp_rd;
    wire [63:0] resp_data;
    raptor_orbit_sum dut(.*);
    always #5 clk = ~clk;

    reg [63:0] regs [0:31];
    reg [31:0] code [0:31];
    reg [31:0] insn;
    reg [63:0] x, y, expected;
    integer pc, i, file, count, nread, error, stalls, delay, max_delay;

    // Start at a falling edge and deliberately change the request bus as
    // soon as the request transfers. Stall the response for selected cases.
    task issue(input [31:0] op, input [63:0] a, input [63:0] b,
               input [63:0] want, input integer fault, hold, latency);
        integer waited;
        begin
            if (req_ready !== 1 || resp_valid !== 0) $fatal(1,"not ready");
            req_insn=op; req_rs1=a; req_rs2=b; req_valid=1;
            @(negedge clk);
            req_valid=0; req_insn=~op; req_rs1=~a; req_rs2=~b;
            waited=0;
            while (resp_valid !== 1) begin
                if (req_ready !== 0 || resp_write !== 0 || waited>=40)
                    $fatal(1,"protocol error or timeout");
                @(negedge clk);
                waited=waited+1;
            end
            if (waited>max_delay) max_delay=waited;
            if (latency>=0 && waited!=latency)
                $fatal(1,"latency %0d, expected %0d",waited,latency);
            repeat (hold+1) begin
                if (req_ready !== 0 || resp_valid !== 1 || resp_write !== 0 ||
                    resp_data !== want || resp_error !== fault[0] || resp_rd !== op[11:7])
                    $fatal(1,"insn=%h n=%h seed=%h got %h err=%b rd=%d, expected %h err=%d",
                           op,a,b,resp_data,resp_error,resp_rd,want,fault);
                if (hold>0) begin
                    hold=hold-1;
                    @(negedge clk);
                end
            end
            resp_ready=1;
            #1;
            if (resp_write !== (!fault && op[11:7]!=0)) $fatal(1,"writeback enable");
            @(posedge clk);
            if (resp_write) regs[resp_rd] <= resp_data;
            @(negedge clk);
            resp_ready=0;
            if (resp_valid !== 0 || req_ready !== 1) $fatal(1,"response did not retire");
        end
    endtask

    initial begin
        max_delay=0;
        repeat (2) @(negedge clk);
        reset=0;
        // Flush a transaction while busy (or a pending fault at limit=0).
        req_insn=32'h00b5050b; req_rs1=1; req_rs2=0; req_valid=1;
        @(negedge clk); req_valid=0; reset=1;
        @(negedge clk); reset=0;
        @(negedge clk);
        if (resp_valid !== 0 || req_ready !== 1) $fatal(1,"reset failed to flush");

        if ($test$plusargs("program")) begin
            for (i=0;i<32;i=i+1) regs[i]=0;
            $readmemh("program.hex",code);
            pc=0;
            while (code[pc]!==32'h00100073) begin
                if (pc>=31) $fatal(1,"missing EBREAK");
                insn=code[pc]; pc=pc+1;
                x=regs[insn[19:15]]; y=regs[insn[24:20]];
                case (insn[6:0])
                    7'h13: begin
                        case (insn[14:12])
                            3'b000: expected=x+{{52{insn[31]}},insn[31:20]};
                            3'b001: expected=x<<insn[25:20];
                            default: $fatal(1,"unexpected OP-IMM");
                        endcase
                        if (insn[11:7]!=0) regs[insn[11:7]]=expected;
                        @(negedge clk);
                    end
                    7'h0b: begin
                        expected=insn[19:15]==0 ? 0 : 64'd560384615385551;
                        issue(insn,x,y,expected,0,2,-1);
                    end
                    default: $fatal(1,"unexpected instruction %h",insn);
                endcase
            end
            if (regs[0]!==0 || regs[10]!==64'd560384615385551 ||
                regs[12]!==64'd560384615385568 || regs[13]!==0)
                $fatal(1,"RV64 register file mismatch");
            $display("RV64 program OK: a0=%0d, a2=%0d, a3=%0d",regs[10],regs[12],regs[13]);
        end

        file=$fopen("vectors.txt","r");
        if (!file) $fatal(1,"missing vectors");
        count=0;
        while (!$feof(file)) begin
            nread=$fscanf(file,"%h %h %h %h %d %d %d\n",insn,x,y,expected,error,stalls,delay);
            if (nread!=7) $fatal(1,"malformed vector %0d",count);
            issue(insn,x,y,expected,error,stalls,delay);
            count=count+1;
        end
        $display("PASS %0d transfers, maximum %0d clocks to valid",count,max_delay);
        $finish;
    end
endmodule
