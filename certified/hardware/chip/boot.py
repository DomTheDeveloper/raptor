"""Compile a topologically ordered call DAG to an RV64 softcore and boot ROM."""

from collections import Counter
from pathlib import Path
from string import Template

HERE = Path(__file__).resolve().parent
MAX_WORDS = 65536
ARGS = ("arg0", "arg1")


def _rtl(words, rd, data_words):
    """Specialize the existing core, checking every edit against the template."""
    core = (HERE.parent / "orbit" / "raptor_core.v").read_text()

    def replace(old, new):
        nonlocal core
        if core.count(old) != 1:
            raise ValueError(f"raptor_core.v changed near {old[:32]!r}")
        core = core.replace(old, new)

    # Preserve the original fetch latency. A case ROM is portable and needs
    # neither memory initialization files nor the host programming interface.
    bits = max(1, (len(words) - 1).bit_length())
    dbits = max(1, (data_words - 1).bit_length())
    start = core.index("    input wire [4:0] debug_reg")
    core = f"""// Generated from hardware/orbit/raptor_core.v. LD at 0 and 8 reads the inputs.
module raptor_chip_cpu #(
    parameter I_BITS = {bits},
    parameter D_BITS = {dbits}
)(
    input wire clk, reset,
    input wire [63:0] arg0, arg1,
""" + core[start:]
    rom = "\n".join(f"                {bits}'d{i}: insn <= 32'h{w:08x};"
                    for i, w in enumerate(words))
    lo = core.index("    // Synchronous instruction memory.")
    hi = core.index("    // Reset the valid mask", lo)
    core = core[:lo] + f"""    reg [31:0] insn;
    always @(posedge clk) begin
        if (state == FETCH && !reset) begin
            case (pc[I_BITS+1:2])
{rom}
                default: insn <= 32'd0;
            endcase
        end
    end

""" + core[hi:]
    replace("wire encoding_ok = f3 == 0 && f7 == 0;",
            "wire encoding_ok = f3 == 0; // funct7 selects the custom unit")
    replace("if (opcode == 7'h03) loaded <= ram[index];", """if (opcode == 7'h03) begin
                if (index == 0) loaded <= arg0;
                else if (index == 1) loaded <= arg1;
                else loaded <= ram[index];
            end""")
    top = Template((HERE / "top.v.in").read_text()).substitute(rd=rd)
    return core + "\n" + top


def build(calls, output):
    """Each call is (unique name, funct7, rs1 value, rs2 value).

    Values and output can be 'arg0', 'arg1', earlier names or 64-bit ints.
    The Verilog needs one matching raptor_orbit_sum dispatcher. The returned
    assembly assembles to exactly the unpadded words in the generated ROM.
    """
    try:
        calls = list(calls)
    except TypeError as exc:
        raise ValueError("expected a sequence of calls") from exc
    if len(calls) >= MAX_WORDS:
        raise ValueError(f"boot program exceeds {MAX_WORDS} instructions")
    names = set(ARGS)
    uses = Counter()

    def consume_later(value):
        if type(value) is int:
            if not -(1 << 63) <= value < (1 << 64):
                raise ValueError(f"constant outside 64-bit range: {value}")
        elif isinstance(value, str) and value in names:
            uses[value] += 1
        else:
            raise ValueError(f"expected a 64-bit integer or a defined value, got {value!r}")

    for call in calls:
        if not isinstance(call, (list, tuple)) or len(call) != 4:
            raise ValueError("expected (name, funct7, rs1, rs2)")
        name, op, lhs, rhs = call
        if not isinstance(name, str) or not name or name in names:
            raise ValueError(f"invalid or duplicate result name {name!r}")
        if type(op) is not int or not 0 <= op < 128:
            raise ValueError(f"custom instruction funct7 outside 0..127: {op!r}")
        consume_later(lhs)
        consume_later(rhs)
        names.add(name)
    consume_later(output)

    words = []
    lines = [".section .text", ".option norvc", ".option norelax", ".globl _start", "_start:"]

    def emit(word, asm):
        if len(words) >= MAX_WORDS:
            raise ValueError(f"boot program exceeds {MAX_WORDS} instructions")
        words.append(word)
        lines.append("    " + asm)

    def immediate(r, n):
        # Balanced 12-bit digits account for ADDI sign extension on RV64.
        low = (n + 2048) % 4096 - 2048
        high = (n - low) >> 12
        if high:
            immediate(r, high)
            emit((12 << 20) | (r << 15) | (1 << 12) | (r << 7) | 0x13,
                 f"slli x{r}, x{r}, 12")
            if not low:
                return
        src = r if high else 0
        emit(((low & 4095) << 20) | (src << 15) | (r << 7) | 0x13,
             f"addi x{r}, x{src}, {low}")

    # x1/x2 are scratch registers. Calls read both operands before writing
    # their destination, so a register or slot can be reused at its last use.
    regs = {}
    slots = {"arg0": 0, "arg1": 8}
    free = list(range(31, 2, -1))
    free_slots = []
    data_words = 2
    spills = 0

    def operand(value, scratch):
        if type(value) is int:
            if value == 0:
                return 0
            immediate(scratch, value if value < 1 << 63 else value - (1 << 64))
            return scratch
        if value in regs:
            return regs[value]
        # Repeated inputs can stay in a register just like intermediate values.
        if value in ARGS and uses[value] > 1 and free:
            scratch = regs[value] = free.pop()
        offset = slots[value]
        emit((offset << 20) | (3 << 12) | (scratch << 7) | 0x03,
             f"ld x{scratch}, {offset}(x0)")
        return scratch

    def release(value):
        if isinstance(value, str):
            uses[value] -= 1
            if not uses[value]:
                if value in regs:
                    free.append(regs.pop(value))
                elif value not in ARGS:
                    free_slots.append(slots.pop(value))

    for name, op, lhs, rhs in calls:
        a = operand(lhs, 1)
        b = a if lhs == rhs else operand(rhs, 2)
        release(lhs)
        release(rhs)
        # Preserve calls even when their result is dead, to propagate errors.
        rd = 0
        if uses[name]:
            if free:
                rd = regs[name] = free.pop()
            else:
                rd = 1
        emit((op << 25) | (b << 20) | (a << 15) | (rd << 7) | 0x0b,
             f".insn r 0x0b, 0, {op}, x{rd}, x{a}, x{b}")
        if rd == 1:
            if not free_slots:
                if data_words >= 256:
                    raise ValueError("boot program exceeds 254 simultaneous spill slots")
                free_slots.append(8 * data_words)
                data_words += 1
            offset = slots[name] = free_slots.pop()
            emit(((offset >> 5) << 25) | (rd << 20) | (3 << 12)
                 | ((offset & 31) << 7) | 0x23, f"sd x{rd}, {offset}(x0)")
            spills += 1

    rd = operand(output, 1)
    emit(0x00100073, "ebreak")
    return {"rtl": _rtl(words, rd, data_words), "words": words,
            "asm": "\n".join(lines) + "\n", "spills": spills, "result_reg": rd}
