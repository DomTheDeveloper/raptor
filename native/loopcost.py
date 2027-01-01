"""Scale the prepared-image microbenchmark to each fixture's logical work."""
from pathlib import Path
from statistics import median
import csv
import json

from speedbench import cases


def report():
    with open('work/kernels.csv') as f:
        kernels = list(csv.DictReader(f))
    summary = json.loads(Path('work/summary.json').read_text())
    lines = ['# How much work is in the transform?', '',
             'This estimate multiplies the warm standalone CPU time per call by the logical call count for each fixture. The final column compares that estimate with measured total CPU time of the corresponding prior RAPTOR program, summed across threads.', '',
             'Real inputs have different cache residency, scheduling and memory traffic. The long video counts every row before packet reuse. Treat this as an order-of-magnitude comparison. It cannot establish exclusive runtime, a speedup bound, or the cost of the new inlined code.', '',
             '| Input | Bytes per plane | Logical calls | Warm RAPTOR ms | Warm C ms | Prior RAPTOR CPU ms | Estimated fraction |',
             '|---|---:|---:|---:|---:|---:|---:|']
    for app, dataset in cases:
        fresh = dataset == 'fresh'
        if app == 'sqlite':
            size, calls = (16385,1536) if fresh else (16384,1024)
        elif app == 'video':
            size, calls = 3840, 2160*{'base':2,'fresh':3,'long':9}[dataset]
        else:
            size, calls = 262144, 24 if fresh else 16
        key = app+'-'+dataset
        times = []
        for side in ('raptor','c'):
            ns = [int(r['cpu_ns'])/int(r['iterations']) for r in kernels
                  if (r['app'],int(r['plane_bytes']),r['variant']) == (app,size,side)]
            assert len(ns) == 40
            times.append(median(ns)*calls/1e6)
        cpu = summary[key]['prior']['cpu_ms']
        lines.append(f'| {key} | {size} | {calls} | {times[0]:.3f} | {times[1]:.3f} | {cpu:.2f} | {100*times[0]/cpu:.2f}% |')
    Path('work/loopcost.md').write_text('\n'.join(lines)+'\n')


if __name__ == '__main__':
    report()
