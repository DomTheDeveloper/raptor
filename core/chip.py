"""Lower a checked scalar program to one autonomous RV64 multi-unit processor."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from certified.hardware.chip.boot import build

ROOT = Path(__file__).resolve().parents[1]
ALU = {
    "ABS.DIFF": "sx < sy ? sy - sx : sx - sy",
    "ADD": "sx + sy", "SUB": "sx - sy",
    "MIN": "sx < sy ? sx : sy", "MAX": "sx > sy ? sx : sy",
    "LT": "{64'd0, sx < sy}", "EQ": "{64'd0, sx == sy}"
}


def fabric(units):
    """Each unit receives one request at a time. Only its latched ID can retire."""
    declarations, ready, results, arithmetic = [], [], [], []
    for unit in units:
        i, op = unit["id"], unit["op"]
        if op in ALU:
            arithmetic.append(f"            7'd{i}: arithmetic = {ALU[op]};")
            continue
        declarations.append(f"""
    wire vr{i}, vv{i}, ve{i};
    wire [63:0] data{i};
    raptor_unit_{i} unit{i}(
        .clk(clk), .reset(reset), .req_insn({{7'b0,req_insn[24:0]}}),
        .req_valid(issue && legal && select_id == 7'd{i}), .req_ready(vr{i}),
        .req_rs1(a), .req_rs2(b),
        .resp_valid(vv{i}), .resp_ready(retire && active == 7'd{i}),
        .resp_rd(), .resp_data(data{i}), .resp_error(ve{i}), .resp_write()
    );""")
        ready.append(f"            7'd{i}: available = vr{i};")
        results.append(f"            7'd{i}: begin valid=vv{i}; fault=ve{i}; value=data{i}; end")
    return f"""module raptor_orbit_sum(
    input wire clk, reset, req_valid,
    output wire req_ready,
    input wire [31:0] req_insn,
    input wire [63:0] req_rs1, req_rs2,
    output wire resp_valid, input wire resp_ready,
    output reg [4:0] resp_rd, output wire [63:0] resp_data,
    output wire resp_error, output wire resp_write
);
    reg busy, rejected;
    reg [6:0] active;
    reg [64:0] saved;
    wire [6:0] select_id = req_insn[31:25];
    wire legal = req_insn[6:0]==7'h0b && req_insn[14:12]==0 && select_id < 7'd{len(units)};
    wire [63:0] a = req_insn[19:15]==0 ? 0 : req_rs1;
    wire [63:0] b = req_insn[24:20]==0 ? 0 : req_rs2;
    wire signed [64:0] sx = {{a[63],a}};
    wire signed [64:0] sy = {{b[63],b}};
    reg [64:0] arithmetic;
    reg valid, fault, available;
    reg [63:0] value;
    assign req_ready = !reset && !busy && (!legal || available);
    wire issue = req_ready && req_valid;
    assign resp_valid = !reset && busy && (rejected || valid);
    wire retire = resp_valid && resp_ready;
    assign resp_error = resp_valid && (rejected || fault);
    assign resp_data = resp_error ? 0 : value;
    assign resp_write = retire && !resp_error && resp_rd != 0;
{chr(10).join(declarations)}
    always @* begin
        case (select_id)
{chr(10).join(ready)}
            default: available = 1;
        endcase
        case (select_id)
{chr(10).join(arithmetic)}
            default: arithmetic = 0;
        endcase
        case (active)
{chr(10).join(results)}
            default: begin valid=1; fault=saved[64]!=saved[63]; value=saved[63:0]; end
        endcase
    end
    always @(posedge clk) begin
        if (reset) begin
            busy <= 0;
            rejected <= 0;
            resp_rd <= 0;
            saved <= 0;
            active <= 0;
        end else if (issue) begin
            busy <= 1;
            active <= select_id;
            rejected <= !legal;
            saved <= arithmetic;
            resp_rd <= req_insn[11:7];
        end else if (retire) busy <= 0;
    end
endmodule
"""

def guarded(rtl, domains):
    # The input contract is sampled on exactly the same edge as the core's
    # operands. Never expose a result outside the admitted input domain.
    tests = []
    for i, dom in enumerate(domains):
        if int(dom["lo"]):
            tests.append(f"arg{i} < 64'd{dom['lo']}")
        tests.append(f"arg{i} > 64'd{dom['hi']}")
    rtl = rtl.replace("module raptor_chip(", "module raptor_compute(")
    return rtl + f"""
module raptor_chip(input wire clk, reset, start, output wire ready,
    input wire [63:0] arg0, arg1, output wire [63:0] result, output wire done, error);
    reg invalid;
    wire failed;
    wire [63:0] value;
    raptor_compute core(.clk(clk),.reset(reset),.start(start),.ready(ready),
        .arg0(arg0),.arg1(arg1),.result(value),.done(done),.error(failed));
    always @(posedge clk) begin
        if (reset) invalid <= 0;
        else if (start && ready) invalid <= {' || '.join(tests)};
    end
    assign error = failed || (invalid && ready);
    assign result = error ? 64'd0 : value;
endmodule
"""


def generate(source, destination):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Choose a new processor output directory")
    with tempfile.TemporaryDirectory(prefix="raptor-chip-") as scratch:
        d = Path(scratch)
        job = subprocess.run(["node", ROOT/"certified/src/chip.js", source, d],
                             text=True, capture_output=True)
        if job.returncode:
            raise ValueError(job.stderr.strip())
        plan = json.loads(job.stdout)
        operand = lambda v: int(v["imm"]) if isinstance(v, dict) else v
        schedule = [(n,op,operand(a),operand(b)) for n,op,a,b in plan["calls"]]
        code = build(schedule, operand(plan["output"]))
        units = plan["units"]
        modules = [(d/f"unit{u['id']}.v").read_text() for u in units if "graph" in u]
        modules += [fabric(units), guarded(code["rtl"],plan["inputs"])]
        files = {"processor.v": "\n".join(modules), "boot.S": code["asm"],
                 "boot.hex": "".join(f"{word:08x}\n" for word in code["words"]),
                 "graphs.json": json.dumps(units, separators=(",",":"))+"\n"}
        plan.update(top="raptor_chip", spills=code["spills"], instructions=len(code["words"]),
                    result_reg=code["result_reg"], clock="single synchronous clock",
                    encoding="custom-0 funct3=0 funct7=unit ID")
        for u in units:
            graph = u.pop("graph", None)
            if graph:
                u.update(states=len(graph["next"]), count_max=graph["limit"])
        plan["sha256"] = {name: hashlib.sha256(body.encode()).hexdigest() for name,body in files.items()}
        files["chip.json"] = json.dumps(plan,indent=2)+"\n"
        destination.mkdir(parents=True)
        try:
            for name,body in files.items():
                (destination/name).write_text(body)
        except OSError:
            shutil.rmtree(destination)
            raise
        return plan
