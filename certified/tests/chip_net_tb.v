// The ordinary Scout testbench checks boot words, custom calls and answers.
// Apply its stimuli to the flattened XC7 netlist and compare every port.
module chip_net_tb;
    chip_tb gold();
    wire ready, done, error;
    wire [63:0] result;
    raptor_chip_xc7 gates(
        .clk(gold.clk), .reset(gold.reset), .start(gold.start),
        .arg0(gold.arg0), .arg1(gold.arg1),
        .ready(ready), .done(done), .error(error), .result(result)
    );

    always @(posedge gold.clk) begin
        #1; // Allow the zero-delay primitives to settle before the falling edge.
        if ({ready,done,error,result} !== {gold.ready,gold.done,gold.error,gold.result})
            $fatal(1, "XC7 job %0d cycle %0d expected %b%b%b/%h got %b%b%b/%h",
                gold.jobs, gold.cycles, gold.ready, gold.done, gold.error, gold.result,
                ready, done, error, result);
    end
endmodule
