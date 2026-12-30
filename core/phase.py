"""Collapse a finite-state composition to a table of intercepts and slopes.
Use exact prefix entries. A mature state returns to itself after a common
period, so each further lap contributes the same gain. No sampled inference.
"""
from math import lcm

MAX_CELLS = 16384
MAX_WORK = 2_000_000


def period_of(edges):
    """Find the depth and common period of all graph components."""
    depths, period = {}, 1
    for root in range(len(edges)):
        path, seen, x = [], {}, root
        while x not in seen and x not in depths:
            seen[x] = len(path)
            path.append(x)
            x = edges[x]
        if x in seen:
            cycle = path[seen[x]:]
            period = lcm(period, len(cycle))
            if period > MAX_CELLS:
                raise ValueError("period exceeds joint table budget")
            for y in cycle:
                depths[y] = 0
            path = path[:seen[x]]
        for y in reversed(path):
            depths[y] = depths[edges[y]]+1
    return max(depths.values()), period


def linear(op, x, y):
    a,b = x
    c,d = y
    if op == 'ADD':
        return a+c, b+d
    if op == 'SUB':
        return a-c, b-d
    if b != d:
        raise ValueError("nonlinear combination of different slopes")
    if op == 'MIN':
        return min(a,c), b
    if op == 'MAX':
        return max(a,c), b
    if op == 'ABS.DIFF':
        return abs(a-c), 0
    if op == 'LT':
        return int(a<c), 0
    if op == 'EQ':
        return int(a==c), 0
    raise ValueError("unrecognized arithmetic instruction")


def reduce_plan(plan):
    graphs = {u['id']:u['graph'] for u in plan['units'] if 'graph' in u}
    if not graphs:
        raise ValueError("expected at least one finite-state operation")
    clocks = [left for _,unit,left,_ in plan['calls'] if unit in graphs]
    if clocks[0] not in ('arg0','arg1') or any(k!=clocks[0] for k in clocks):
        raise ValueError("graph counts must share one input")
    count = int(clocks[0][-1])
    seed = plan['inputs'][1-count]
    lo, hi = int(seed['lo']),int(seed['hi'])
    width = 1 << (hi-lo).bit_length()
    depth, period = 0, 1
    for graph in graphs.values():
        d,p = period_of(graph['next'])
        depth, period = max(depth,d),lcm(period,p)
    prefix = (depth+period-1)//period*period
    span = prefix+period
    nstates = sum(len(g['next']) for g in graphs.values())
    if span*width>MAX_CELLS or span*(2*nstates+width*len(plan['calls']))>MAX_WORK:
        raise ValueError("joint expansion too large, use the circuit or chip backend")
    tables = {}
    for tag,g in graphs.items():
        weights,edges = list(map(int,g['weight'])),g['next']
        positions,totals = list(range(len(edges))),[0]*len(edges)
        rows = []
        for i in range(span+period):
            rows.append((positions,totals))
            if i>=span and positions!=rows[i-period][0]:
                raise ValueError("period certificate failed")
            if g['result']=='sum':
                totals = [x+weights[j] for x,j in zip(totals,positions)]
            positions = [edges[j] for j in positions]
        tables[tag] = rows

    def cell(index, start):
        mature = index>=prefix
        q0 = index//period
        values = {'arg'+str(count):(index%period,period) if mature else (index,0),
                  'arg'+str(1-count):(start,0)}
        def get(name):
            return (int(name['imm']),0) if isinstance(name,dict) else values[name]
        for result,tag,left,right in plan['calls']:
            x,y = get(left),get(right)
            if tag in graphs:
                j,slope = y
                if slope or not 0<=j<len(graphs[tag]['next']):
                    raise ValueError("graph seed must be phase-invariant and in range")
                pos,total = tables[tag][index]
                if graphs[tag]['result']=='state':
                    v = pos[j],0
                else:
                    gain = tables[tag][index+period][1][j]-total[j] if mature else 0
                    v = total[j]-q0*gain, gain
            else:
                v = linear(plan['units'][tag]['op'],x,y)
            values[result] = v
        a,b = get(plan['output'])
        if not all(-(1<<63)<=z<1<<63 for z in (a,b)):
            raise ValueError("coefficient exceeds signed word")
        return [a,b]

    rows = [cell(i,j+lo) if j<=hi-lo else [0,0] for i in range(span) for j in range(width)]
    def bits(k):
        return max(max(x[k],~x[k]).bit_length()+1 for x in rows)
    return dict(count=count, seed_base=lo, stride=width, transient=depth,
                prefix=prefix, period=period, coefficients=rows, signed_bits=[bits(0),bits(1)])


def evaluate(spec, args):
    n = args[spec['count']]
    key = min(n,spec['prefix']+n%spec['period'])
    col = args[1-spec['count']]-spec['seed_base']
    a,b = spec['coefficients'][key*spec['stride']+col]
    return a + b*(n//spec['period'])

def plan_source(source, folder):
    import json
    from pathlib import Path
    import subprocess
    node = Path(__file__).resolve().parents[1]/'certified/src/chip.js'
    result = subprocess.run(['node',node,source,folder],text=True,capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr.strip() or 'chip planner failed')
    plan = json.loads(result.stdout)
    return plan,reduce_plan(plan)
