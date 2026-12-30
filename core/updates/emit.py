#!/usr/bin/env python3
"""Derive and check the bounded incremental seven-report ABI from row programs."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[1] / "reductions"))
import rows, shared

N, Q, P = 1048576, 81920, 54000000
NAMES = "canceled flat invoice rescale revenue risk units".split()
EXPECTED = [[0,0,0],[15,0,0],[0,0,1],[0,0,1],[0,0,1],[0,-7,1],[0,1,0]]
BASIS = [(0,0), (1,0), (1,1)]

def require(test, msg):
    if not test:
        raise ValueError("UpdatePlanError: " + msg)

def generate(paths):
    pairs = []
    for path in paths:
        src = Path(path).read_bytes()
        v = rows.program(src.decode("ascii"))
        pairs.append((v, hashlib.sha256(src).hexdigest()))
    pairs.sort(key=lambda t:t[0]["name"])
    views = [v for v,h in pairs]
    require([v["name"] for v in views] == NAMES, "provide " + ", ".join(NAMES) + " once each")
    basis, coeff = shared.derive(views)
    require(coeff == EXPECTED, "unsupported output layout or edited formula")
    # Verify coordinates directly in Z[q,p], without repeating elimination.
    for v,c in zip(views,coeff):
        require(v["poly"] == {term:k for term,k in zip(BASIS,c) if k}, "invalid reconstruction")
    require([views[i]["poly"] for i in basis] == [{(1,0):1},{(1,1):1}], "unexpected basis")
    # Absolute bounds cover an old row and a new row plus the prior state.
    caps = [1, Q, Q*P]
    edit = [(N+2)*v for v in caps]
    out = [N*sum(abs(k)*m for k,m in zip(c,caps)) for c in coeff]
    require(max(edit+out)<2**63 and max(Q,P)<2**31, "unguarded word arithmetic")
    plan = dict(inputs=NAMES, source_sha256=[h for v,h in pairs], domain=dict(N=N,Q=Q,P=P),
                basis=[views[i]["name"] for i in basis], terms=["q",["*","p","q"]],
                edit_bounds=edit[1:], count_bound=edit[0], output_bounds=out,
                reconstruction=coeff, word=True, abi="nano_one+nano_many",
                rules=["coordinate-reconstruction", "signed-intervals", "zero-vacancy",
                       "replacement-prefix", "ordered-prefix-commit"])
    header = ['#pragma once','#include "abi.h"', f'constexpr size_t MAX_SLOTS={N};',
              f'constexpr int32_t MAX_Q={Q},MAX_P={P};',
              'inline bool in_domain(int32_t q,int32_t p){',
              '    return (uint32_t(q)+MAX_Q <= 2u*MAX_Q) & (uint32_t(p)+MAX_P <= 2u*MAX_P);',
              '}', 'inline void render(Stats state,int64_t *out){',
              '    const auto [n,u,t]=state;']
    for i,c in enumerate(coeff):
        expr = ' + '.join(f'({k}LL)*{name}' for k,name in zip(c,('n','u','t')) if k) or '0'
        header.append(f'    out[{i}]={expr};')
    return {"abi.h":(HERE/'abi.h').read_bytes(),
            "kernel.cpp":(HERE/'kernel.in').read_bytes(),
            "plan.h":('\n'.join(header+['}'])+'\n').encode(),
            "plan.json":(json.dumps(plan,indent=2,sort_keys=True)+'\n').encode()}

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out",type=Path)
    ap.add_argument("inputs",type=Path,nargs="+")
    a=ap.parse_args()
    try:
        files=generate(a.inputs)
    except (ValueError, OSError, SyntaxError) as exc:
        ap.error(str(exc))
    a.out.mkdir(parents=True, exist_ok=True)
    for name,buf in files.items():
        (a.out/name).write_bytes(buf)
if __name__ == "__main__":
    main()
