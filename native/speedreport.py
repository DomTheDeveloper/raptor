"""Recompute elapsed-time comparisons from matched rounds in speed/runs.csv."""
from speedbench import labels, cases
from pathlib import Path
from statistics import median
import random, csv, json

rng = random.Random(10081)
rows = list(csv.DictReader(open('speed/runs.csv')))
assert len(rows) == 4*20*len(cases)
table = ['# Native pipeline measurements', '',
         'Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.', '',
         '| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |',
         '|---|---:|---:|---:|---:|---:|---:|']
memory = ['## Resource costs', '',
          'Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.', '',
          '| Input | Median CPU ms | Median peak KiB | Executable bytes |',
          '|---|---:|---:|---:|']
summary = {}


def savings(ref, current):
    def pct(x,y):
        return 100 * (1 - median(y)/median(x))
    sample = []
    for _ in range(5000):
        idx = rng.choices(range(20),k=20)
        sample.append(pct([ref[i] for i in idx],[current[i] for i in idx]))
    sample.sort()
    return [pct(ref,current),sample[125],sample[4874]]


def display(nums):
    return f'{nums[0]:+.1f}% ({nums[1]:+.1f} to {nums[2]:+.1f})'


for a,d in cases:
    key = a+'-'+d
    series = {v:sorted((r for r in rows if (r['app'],r['dataset'],r['variant'])==(a,d,v)),
                       key=lambda r:int(r['round'])) for v in labels}
    for seq in series.values():
        assert [int(r['round']) for r in seq] == list(range(20))
        assert sorted(int(r['position']) for r in seq) == sorted(list(range(4))*5)
    elapsed = {v:[float(r['wall_ms']) for r in seq] for v,seq in series.items()}
    result = {v:{k:median(float(r[k]) for r in seq)
              for k in ('wall_ms','cpu_ms','peak_kib','exe_bytes')} for v,seq in series.items()}
    times = ' | '.join(f"{result[v]['wall_ms']:.2f}" for v in labels)
    for ref in ('prior','c'):
        result['vs_'+ref] = savings(elapsed[ref],elapsed['raptor'])
    table.append(f"| {key} | {times} | {display(result['vs_prior'])} | {display(result['vs_c'])} |")
    costs = []
    for k in ('cpu_ms','peak_kib','exe_bytes'):
        costs.append(' / '.join(format(result[v][k],'.2f' if k=='cpu_ms' else '.0f')
                                for v in ('prior','raptor','c')))
    memory.append('| '+key+' | '+' | '.join(costs)+' |')
    summary[key] = result
Path('speed/summary.json').write_text(json.dumps(summary,indent=2)+'\n')
body = '\n'.join(table+['']+memory)+'\n'
Path('speed/results.md').write_text(body)
print(body)
