// Single-issue 64-bit Raptor core. Supply one matching raptor_orbit_sum.
// See certified/CHIP.md for the boot program and processor interface.
module raptor_core #(
    parameter I_BITS = 8,  // log2 of instruction words
    parameter D_BITS = 8,  // log2 of data doublewords
    parameter BOOT_HEX = ""
)(
    input wire clk, input wire reset,
    input wire prog_we, input wire [I_BITS-1:0] prog_addr,
    input wire [31:0] prog_word,
    input wire [4:0] debug_reg, output wire [63:0] debug_data,
    output reg [63:0] pc, output wire stopped, output reg [2:0] fault
);
    localparam FETCH=3'd0, EXEC=3'd1, WAIT_UNIT=3'd2, LOAD=3'd3, STOP=3'd4;
    localparam OK=3'd0, ILLEGAL=3'd1, BAD_ARG=3'd2, ALIGN=3'd3,
               FETCH_RANGE=3'd4, DATA_RANGE=3'd5;
    reg [2:0] state;
    assign stopped = state == STOP;

    // Synchronous instruction memory. Reset permits host writes only.
    reg [31:0] code [0:(1<<I_BITS)-1];
    reg [31:0] insn;
    generate if (BOOT_HEX != "") begin : boot
        initial $readmemh(BOOT_HEX,code);
    end endgenerate
    always @(posedge clk) begin
        if (reset && prog_we) code[prog_addr] <= prog_word;
        if (state == FETCH && !reset) insn <= code[pc[I_BITS+1:2]];
    end

    // Reset the valid mask, allowing two asynchronous reads from LUT RAM.
    // The debug port borrows read port A once execution has stopped.
    reg [63:0] regs [0:31];
    reg [31:0] valid;
    wire [4:0] ra = stopped ? debug_reg : insn[19:15];
    wire [4:0] rb = insn[24:20];
    wire [4:0] rd = insn[11:7];
    wire [63:0] a = valid[ra] ? regs[ra] : 64'd0;
    wire [63:0] b = valid[rb] ? regs[rb] : 64'd0;
    assign debug_data = stopped ? a : 64'd0;

    wire [6:0] opcode = insn[6:0];
    wire [2:0] f3 = insn[14:12];
    wire [6:0] f7 = insn[31:25];
    wire [63:0] imm = {{52{insn[31]}},insn[31:20]};
    wire [63:0] upper = {{32{insn[31]}},insn[31:12],12'b0};
    wire [63:0] b_disp = {{51{insn[31]}},insn[31],insn[7],insn[30:25],insn[11:8],1'b0};
    wire [63:0] j_disp = {{43{insn[31]}},insn[31],insn[19:12],insn[20],insn[30:21],1'b0};
    wire [63:0] s_disp = {{52{insn[31]}},insn[31:25],insn[11:7]};
    wire [63:0] fallthrough_pc = pc + 64'd4;

    // No instruction fetch or register write is allowed during unit execution.
    wire custom = opcode == 7'h0b;
    wire encoding_ok = f3 == 0 && f7 == 0;
    wire request = !reset && state == EXEC && custom && encoding_ok;
    wire accept = !reset && state == WAIT_UNIT;
    wire ready, reply, error, write_reply;
    wire [4:0] reply_rd;
    wire [63:0] reply_data;
    raptor_orbit_sum orbit(
        .clk(clk), .reset(reset),
        .req_valid(request), .req_ready(ready), .req_insn(insn),
        .req_rs1(a), .req_rs2(b), .resp_ready(accept), .resp_valid(reply),
        .resp_error(error), .resp_write(write_reply),
        .resp_rd(reply_rd), .resp_data(reply_data)
    );

    wire store = opcode == 7'h23;
    wire [63:0] addr = a + (store ? s_disp : imm);
    wire [D_BITS-1:0] index = addr[D_BITS+2:3];
    reg [63:0] ram [0:(1<<D_BITS)-1];
    reg [63:0] loaded;
    reg [2:0] cause;
    always @(posedge clk) begin
        if (!reset && state == EXEC && cause == OK) begin
            if (store) ram[index] <= b;
            if (opcode == 7'h03) loaded <= ram[index];
        end
    end

    reg take;
    always @* begin
        case (f3)
            3'b000: take = a == b;
            3'b001: take = a != b;
            3'b100: take = $signed(a) < $signed(b);
            3'b101: take = $signed(a) >= $signed(b);
            3'b110: take = a < b;
            3'b111: take = a >= b;
            default: take = 0;
        endcase
    end

    wire immediate = opcode == 7'h13;
    wire [63:0] rhs = immediate ? imm : b;
    wire shift = f3 == 1 || f3 == 5;
    reg [63:0] value, target;
    reg write_reg, halt;
    always @* begin
        value = 0;
        target = fallthrough_pc;
        write_reg = 0;
        halt = 0;
        cause = OK;
        case (opcode)
            7'h37: begin write_reg = 1; value = upper; end
            7'h17: begin write_reg = 1; value = pc + upper; end
            7'h13, 7'h33: begin
                write_reg = 1;
                if (immediate && shift && !(insn[31:26] == 0 ||
                    (insn[31:26] == 6'h10 && f3 == 5))) cause = ILLEGAL;
                if (!immediate && !(f7 == 0 ||
                    (f7 == 7'h20 && (f3 == 0 || f3 == 5)))) cause = ILLEGAL;
                case (f3)
                    0: value = !immediate && insn[30] ? a - b : a + rhs;
                    1: value = a << rhs[5:0];
                    2: value = {63'd0, $signed(a) < $signed(rhs)};
                    3: value = {63'd0, a < rhs};
                    4: value = a ^ rhs;
                    5: if (insn[30]) value = $signed(a) >>> rhs[5:0];
                       else value = a >> rhs[5:0];
                    6: value = a | rhs;
                    7: value = a & rhs;
                endcase
            end
            7'h63: begin
                if (f3 == 2 || f3 == 3) cause = ILLEGAL;
                if (take) target = pc + b_disp;
            end
            7'h6f, 7'h67: begin
                write_reg = 1;
                value = fallthrough_pc;
                if (opcode == 7'h6f) target = pc + j_disp;
                else if (f3 != 0) cause = ILLEGAL;
                else target = (a + imm) & ~64'd1;
            end
            7'h03, 7'h23: begin
                if (f3 != 3) cause = ILLEGAL;
                else if (addr[2:0] != 0) cause = ALIGN;
                else if (|addr[63:D_BITS+3]) cause = DATA_RANGE;
            end
            7'h0b: if (!encoding_ok) cause = ILLEGAL;
            7'h73: if (insn == 32'h00100073) halt = 1;
                   else cause = ILLEGAL;
            default: cause = ILLEGAL;
        endcase
        if (target[1:0] != 0) cause = ALIGN;
    end

    // All writebacks use one port. insn stays stable until the next FETCH.
    wire [4:0] dest = accept ? reply_rd : rd;
    wire [63:0] data = accept ? reply_data : (state == LOAD ? loaded : value);
    wire commit = (state == EXEC && cause == OK && write_reg) ||
                  state == LOAD || (accept && write_reply);
    always @(posedge clk) begin
        if (reset) valid <= 0;
        else if (commit && dest != 0) begin
            regs[dest] <= data;
            valid[dest] <= 1;
        end
    end

    always @(posedge clk) begin
        if (reset) begin
            state <= FETCH;
            pc <= 0;
            fault <= OK;
        end else case (state)
            FETCH: if (|pc[63:I_BITS+2]) begin
                fault <= FETCH_RANGE;
                state <= STOP;
            end else state <= EXEC;
            EXEC: if (cause != OK || halt) begin
                state <= STOP;
                fault <= cause;
            end else if (custom) begin
                if (ready) state <= WAIT_UNIT;
            end else if (opcode == 7'h03) state <= LOAD;
            else begin
                pc <= target;
                state <= FETCH;
            end
            WAIT_UNIT: if (reply) begin
                if (error) begin
                    fault <= BAD_ARG;
                    state <= STOP;
                end else begin
                    pc <= fallthrough_pc;
                    state <= FETCH;
                end
            end
            LOAD: begin
                pc <= fallthrough_pc;
                state <= FETCH;
            end
            STOP: state <= STOP;
            default: begin state <= STOP; fault <= ILLEGAL; end
        endcase
    end
endmodule
