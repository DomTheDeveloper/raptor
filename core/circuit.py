"""Compile the checked scalar DAG to pipelined or parallel RTL."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from .chip import ALU, ROOT


def operand(value):
    if isinstance(value, dict):
        return f"64'h{int(value['imm']) & ((1 << 64) - 1):016x}"
    return {"arg0": "input0", "arg1": "input1"}.get(value, value)


def arithmetic(name, op, lhs, rhs):
    # Reuse the processor's signed 65-bit expressions and overflow check.
    expr = ALU[op].replace("sx", name + "_x").replace("sy", name + "_y")
    return f"""
    wire signed [64:0] {name}_x = $signed({operand(lhs)});
    wire signed [64:0] {name}_y = $signed({operand(rhs)});
    wire [64:0] {name}_wide = {expr};
    wire [63:0] {name} = {name}_wide[63:0];
    wire {name}_error = {name}_wide[64] != {name}_wide[63];"""


def instance(name, unit, lhs, rhs, deps):
    valid = " && ".join(["enabled", f"!{name}_issued"] + [d + "_valid" for d in deps])
    return f"""
    reg {name}_issued;
    wire {name}_ready, {name}_valid, {name}_error;
    wire [63:0] {name};
    wire {name}_request = {valid};
    always @(posedge clk) begin
        if (reset || finish) {name}_issued <= 0;
        else if ({name}_request && {name}_ready) {name}_issued <= 1;
    end
    raptor_unit_{unit} node_{name}(
        .clk(clk), .reset(reset),
        .req_valid({name}_request), .req_ready({name}_ready),
        .req_insn(32'h0020818b), // fixed custom-0 x3,x1,x2 selects both data inputs
        .req_rs1({operand(lhs)}), .req_rs2({operand(rhs)}),
        .resp_valid({name}_valid), .resp_ready(finish),
        .resp_data({name}), .resp_error({name}_error), .resp_rd(), .resp_write()
    );"""


def circuit(plan):
    # An ALU path is combinational. Its consumers wait only for the nearest
    # graph producers on that path. A producer holds its reply until *all*
    # calls complete, so fanout needs no data copies or per-consumer queues.
    nodes, instances, faults = [], [], []
    frontier = {"arg0": set(), "arg1": set()}
    depth = {}
    for name, unit, lhs, rhs in plan["calls"]:
        deps = set()
        for value in (lhs, rhs):
            if isinstance(value, str):
                deps.update(frontier[value])
        spec = plan["units"][unit]
        if "graph" in spec:
            depth[name] = 1 + max((depth[d] for d in deps), default=0)
            frontier[name] = {name}
            requires = sorted(deps)
            instances.append(dict(name=name, unit=unit, requires=requires, depth=depth[name]))
            nodes.append(instance(name, unit, lhs, rhs, requires))
        else:
            frontier[name] = deps
            nodes.append(arithmetic(name, spec["op"], lhs, rhs))
        # Include dead calls too. Their failures are observable in the source.
        faults.append(name + "_error")
    plan.update(instances=instances, graph_instances=len(instances),
                graph_depth=max(depth.values(), default=0), alu_nodes=len(nodes)-len(instances))
    complete = " && ".join(name + "_valid" for name in depth) or "1'b1"
    checks = []
    for i, dom in enumerate(plan["inputs"]):
        if int(dom["lo"]):
            checks.append(f"arg{i} < 64'd{dom['lo']}")
        checks.append(f"arg{i} > 64'd{dom['hi']}")
    return f"""
// One job at a time. Input-only nodes may launch on the start edge.
// Graph replies stay valid for every consumer until the common finish edge.
module raptor_circuit(
    input wire clk, reset, start,
    output wire ready,
    input wire [63:0] arg0, arg1,
    output reg [63:0] result,
    output reg done, error
);
    reg running, invalid;
    reg [63:0] saved0, saved1;
    assign ready = !reset && !running;
    wire accept = start && ready;
    wire outside = {' || '.join(checks)};
    wire enabled = running ? !invalid : accept && !outside;
    wire [63:0] input0 = running ? saved0 : arg0;
    wire [63:0] input1 = running ? saved1 : arg1;
    wire finish;
{chr(10).join(nodes)}

    assign finish = running && (invalid || ({complete}));
    wire failed = invalid || {' || '.join(faults)};
    always @(posedge clk) begin
        done <= 0;
        if (reset) begin
            running <= 0;
            invalid <= 0;
            error <= 0;
            result <= 0;
        end else if (accept) begin
            running <= 1;
            saved0 <= arg0;
            saved1 <= arg1;
            invalid <= outside;
            error <= 0;
            result <= 0;
        end else if (finish) begin
            running <= 0;
            done <= 1;
            error <= failed;
            result <= failed ? 64'd0 : {operand(plan["output"])};
        end
    end
endmodule
"""


def generate(source, destination, parallel=False):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Choose a new circuit output directory")
    with tempfile.TemporaryDirectory(prefix="raptor-circuit-") as scratch:
        folder = Path(scratch)
        job = subprocess.run(["node", ROOT / "certified/src/chip.js", source, folder],
                             text=True, capture_output=True)
        if job.returncode:
            raise ValueError(job.stderr.strip())
        plan = json.loads(job.stdout)
        units = plan["units"]
        # Choose before rendering the parallel network. Only the joint
        # reduction is optional. Never fall back on an invalid source.
        from .phase import reduce_plan
        from .phase_rtl import render
        spec = None
        reason = "forced parallel lowering"
        if not parallel:
            try:
                spec = reduce_plan(plan)
            except ValueError as error:
                reason = str(error)
        files = {"graphs.json": json.dumps(units, separators=(",", ":")) + "\n"}
        if spec is None:
            modules = [(folder / f"unit{u['id']}.v").read_text() for u in units if "graph" in u]
            modules.append(circuit(plan))
            files["circuit.v"] = "\n".join(modules)
            plan.update(top="raptor_circuit", backend="parallel", reason=reason)
        else:
            files["circuit.v"] = render(spec, plan["inputs"])
            files["table.json"] = json.dumps(spec, separators=(",", ":")) + "\n"
            plan.update(top="raptor_phase", backend="phase", stages=3,
                        initiation_interval=1, phase={k:v for k,v in spec.items() if k!="coefficients"})
        plan.update(clock="single synchronous clock")
        for unit in units:
            graph = unit.pop("graph", None)
            if graph:
                unit.update(states=len(graph["next"]), count_max=graph["limit"])
        plan["sha256"] = {name: hashlib.sha256(body.encode()).hexdigest()
                          for name, body in files.items()}
        files["circuit.json"] = json.dumps(plan, indent=2) + "\n"
        destination.mkdir(parents=True)
        try:
            for name, body in files.items():
                (destination / name).write_text(body)
        except OSError:
            shutil.rmtree(destination)
            raise
        return plan
