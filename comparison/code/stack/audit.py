#!/usr/bin/env python3
"""Replay constant stack effects in linked Linux x86-64 ledger executables.

The compiler proves a shape invariant separately: each nested recursive edge
at least halves the remaining row count, rounding up.  This checker assigns
byte weights to the corresponding machine-code edges.  It does not infer
the source invariant, data-pointer safety or syscall semantics from x86.
"""
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys


class StackError(ValueError):
    pass


def check(ok, reason):
    if not ok:
        raise StackError(reason)


def instruction(text, code, pc):
    decoded = text.split('#')[0].strip().split(None, 1)
    check(decoded, f'{pc:#x} incomplete disassembly')
    if decoded[0] == '{evex}':
        # GNU objdump can display an explicit encoding before a vector
        # mnemonic. Retain the entire operand string for trace() below.
        check(code.startswith(b'\x62') and len(code) >= 6 and len(decoded) == 2,
              f'{pc:#x} inconsistent EVEX encoding')
        decoded = decoded[1].split(None, 1)
        check(decoded[0].startswith('v') and PLAIN.fullmatch(decoded[0]),
              f'{pc:#x} unsupported EVEX instruction')
    return decoded[0], decoded[1] if len(decoded)>1 else ''


def decode(path):
    raw = path.read_bytes()
    check(raw[:6] == b'\x7fELF\x02\x01' and struct.unpack_from('<HH', raw, 16) == (2, 62),
          'expected a static Linux x86-64 executable')
    start, phoff = struct.unpack_from('<QQ', raw, 24)
    phsize, count = struct.unpack_from('<HH', raw, 54)
    segments = []
    for i in range(count):
        kind, flags, off, pc, _, size = struct.unpack_from('<IIQQQQ', raw, phoff + phsize * i)
        check(kind not in (2, 3), 'dynamic loader is outside the stack model')
        if kind == 1 and flags & 1:
            check(not flags & 2 and off + size <= len(raw), 'unexpected executable mapping')
            segments.append((pc, pc + size, off - pc))
    # Use the linked image, including its actual immediate operands and targets.
    text = subprocess.check_output(['objdump', '-dwz', '--', str(path)], text=True)
    ops = {}
    for line in text.splitlines():
        parts = line.split('\t')
        if len(parts) < 3 or not re.fullmatch(r'\s*[0-9a-f]+:', parts[0]):
            continue
        pc = int(parts[0].strip()[:-1], 16)
        code = bytes.fromhex(parts[1])
        end = pc + len(code)
        offsets = [pc + d for a,b,d in segments if a <= pc and end <= b]
        check(len(offsets) == 1 and code and code == raw[offsets[0]:offsets[0]+len(code)],
              f'{pc:#x} missing or inconsistent instruction bytes')
        check(pc not in ops, f'{pc:#x} repeated instruction')
        op, arg = instruction(parts[2], code, pc)
        if op in ('rep','repz') and arg in ('ret','retq'):
            op, arg = 'ret', ''
        ops[pc] = op, arg, end
    check(start in ops, 'entry missing from disassembly')
    return start, ops, hashlib.sha256(raw).hexdigest()


REGSP = re.compile(r'%(?:rsp|esp|sp|spl)\b')
MEMSP = re.compile(r'(-?(?:0x[0-9a-f]+|[0-9]+))?\(%rsp\)')
IMM = re.compile(r'\$(-?(?:0x[0-9a-f]+|[0-9]+)),%rsp')
GPR = re.compile(r'%(?:r(?:ax|bx|cx|dx|si|di|bp|[89]|1[0-5]))')
BRANCH = set('ja jae jb jbe je jg jge jl jle jmp jne jns js jo jno jp jnp jcxz jecxz jrcxz'.split())
# Only non-stack instructions used in these generated binaries.  Their explicit
# operands are checked below.  The GNU disassembler prints AT&T destinations last.
PLAIN = re.compile(
    r'(?:add|adc|and|sub|sbb|or|xor|cmp|inc|dec|test|neg|not|mul|imul|mulx|div|idiv|'
    r'shr|shl|sar|sal|rol|ror|shrd|shld|mov|movabs|mov[zs][bwl]|lea|bsr|bsf|popcnt|'
    r'blsr|bzhi|lzcnt|tzcnt|bt|bts|xchg|shlx|shrx|sarx|andn|xadd|bswap)[bwlq]?|'
    r'(?:cmov|set)(?:a|ae|b|be|e|ne|g|ge|l|le|ns|s|o|no|p|np)|'
    r'(?:v?(?:mov|pxor|padd|psub|pmul|pmov|pbroad|perm|pinsr|pshuf|punpck|extract|insert|'
    r'psra|pblend|pcmpeq|por|pand|psrl|psll|pmax|pmin|broadcast|xorps|xorpd|shuf)[a-z0-9]*)|'
    r'kmov[bwdq]|vzeroupper|cltq|cqto|cltd|endbr64|cld|syscall|movslq|movsbl|movsbq'
)


def target(pc, arg):
    token = arg.split()[0] if arg else ''
    check(re.fullmatch('[0-9a-f]+', token), f'{pc:#x} indirect control transfer')
    return int(token, 16)


def trace(entry, root, ops, starts):
    """Compute local path maxima and the displacement taken into each call."""
    todo = [(entry, 0)]
    joins = {}
    peak = red = returns = 0
    edges = []
    while todo:
        pc, depth = todo.pop()
        check(pc in ops, f'{pc:#x} missing branch target')
        if pc in joins:
            check(depth == joins[pc], f'{pc:#x} inconsistent stack join {depth}/{joins[pc]}')
            continue
        joins[pc] = depth
        op, arg, nxt = ops[pc]
        if op in ('ret','retq'):
            check(not depth and not arg and entry != root, f'{pc:#x} unbalanced return')
            returns += 1
            continue
        if op in ('ud2', 'int3'):
            continue
        if op in ('call','callq'):
            edges.append((target(pc,arg), depth+8, pc, 'call'))
        elif op in BRANCH:
            dest = target(pc,arg)
            if dest in starts and dest != entry:
                check(depth==0, f'{pc:#x} tail transfer with live stack')
                edges.append((dest, 0, pc, 'tail'))
            else:
                todo.append((dest,depth))
            if op == 'jmp':
                continue
        elif op == 'push':
            # No 16-bit pushes, memory operands or stack-switching instructions.
            check(GPR.fullmatch(arg) or re.fullmatch(r'\$(?:0x)?[0-9a-f]+',arg),
                  f'{pc:#x} unrecognized push {arg}')
            depth += 8
        elif op == 'pop':
            check(GPR.fullmatch(arg), f'{pc:#x} unrecognized pop {arg}')
            depth -= 8
        elif op in ('sub','add') and IMM.fullmatch(arg):
            imm = int(IMM.fullmatch(arg)[1], 0)
            if imm >= 2**63:
                imm -= 2**64
            depth += imm if op=='sub' else -imm
        elif op=='lea' and arg.endswith(',%rsp') and MEMSP.fullmatch(arg[:-5]):
            depth -= int(MEMSP.fullmatch(arg[:-5])[1] or '0', 0)
        elif op in ('nop','nopl','nopw') or (op in ('data16','cs') and
                re.fullmatch(r'(?:(?:data16|cs) )*nop(?:w|l)?(?: .*)?',arg)):
            pass
        elif op in ('rep','repz') and re.match(r'(?:stos|movs)[bwlq]?\s',arg):
            check(not REGSP.search(arg),f'{pc:#x} stack string instruction')
        else:
            check(PLAIN.fullmatch(op), f'{pc:#x} unsupported opcode {op} {arg}')
            if REGSP.search(arg):
                check(op!='xchg' and op!='mulx', f'{pc:#x} ambiguous stack effect')
                for ref in MEMSP.finditer(arg):
                    # LEA computes an address but performs no access.  Negative
                    # displacements on real accesses are measured below RSP.
                    off = int(ref[1] or '0', 0)
                    if op == 'lea':
                        check(off>=0 or arg=='-0x2000(%rsp),%r15',
                              f'{pc:#x} unrecognized below-stack address')
                    else:
                        red = max(red, -off)
                        peak = max(peak, depth-off)
                rest = MEMSP.sub('mem',arg)
                if REGSP.search(rest):
                    check((op.startswith(('cmp','test')) and '(' not in rest) or
                          (op=='mov' and re.fullmatch(r'%rsp,%[a-z0-9]+',rest) and
                           not REGSP.fullmatch(rest.split(',')[-1])),
                          f'{pc:#x} unsupported stack operand {op} {arg}')
        check(depth >= 0, f'{pc:#x} stack grows above caller')
        peak = max(peak, depth)
        todo.append((nxt,depth))
    return dict(peak=peak,red=red,count=len(joins),edges=edges,returns=returns)


def audit(executable):
    start, ops, sha = decode(Path(executable))
    starts = {start}
    for pc,(op,arg,_) in ops.items():
        if op in ('call','callq') and arg and arg[0] != '*':
            starts.add(target(pc,arg))
    frames = {}
    pending = [start]
    while pending:
        entry = pending.pop()
        if entry in frames:
            continue
        f = frames[entry] = trace(entry,start,ops,starts)
        pending.extend(dst for dst,_,_,_ in f['edges'])
    recursive = {u for u,f in frames.items() if any(u==v for v,_,_,_ in f['edges'])}
    rec = next(iter(recursive)) if len(recursive)==1 else None
    per = max((weight for u,f in frames.items() for v,weight,_,_ in f['edges'] if u==v),default=0)
    # Remove recursive self-edges.  The remaining graph must be acyclic. Each
    # path in the original graph is this fixed cost plus zero or more copies
    # of a self-edge, each costing at most perLevelBytes.
    results = {}
    recursivePaths = {}
    def longest(u,active):
        check(u not in active, f'{u:#x} mutual recursion')
        if u in results:
            return results[u]
        result = frames[u]['peak']
        childrenHaveRecursion = False
        for v,weight,_,_ in frames[u]['edges']:
            if v!=u:
                result=max(result,weight+longest(v,active|{u}))
                childrenHaveRecursion |= recursivePaths[v]
        check(not (u in recursive and childrenHaveRecursion), 'nested recursive components')
        recursivePaths[u] = u in recursive or childrenHaveRecursion
        results[u]=result
        return result
    base=longest(start,set())
    facts=[]
    for u,f in sorted(frames.items()):
        facts.append(dict(pc=hex(u),localBytes=f['peak'],redZoneBytes=f['red'],
                          instructions=f['count'],returns=f['returns'],
                          edges=[dict(pc=hex(p),target=hex(dst),bytes=w,kind=k)
                                 for dst,w,p,k in sorted(f['edges'],key=lambda e:e[2])]))
    return dict(baseBytes=base,perLevelBytes=per,entry=hex(start),
                recursivePCs=[hex(v) for v in sorted(recursive)],
                recursivePC=hex(rec) if rec is not None else None,
                rule='baseBytes + perLevelBytes * ceil(log2(max(1,n)))',
                model='Direct linked frames, stable ABI returns, source halving invariant. Excludes initial OS stack, signals and kernel space.',
                executableSHA256=sha,functions=facts)


if __name__ == '__main__':
    if len(sys.argv)!=2:
        sys.exit('Usage: python3 audit.py EXECUTABLE')
    try:
        print(json.dumps(audit(sys.argv[1]),indent=2))
    except (StackError,OSError,struct.error,subprocess.CalledProcessError) as error:
        sys.exit('StackProofError — '+str(error))
