"""Interval estimates for the existing alternating-order hot-loop test."""
from pathlib import Path
from statistics import median
import csv,random

def report():
    rng=random.Random(78103)
    rows=list(csv.DictReader(open('work/kernels.csv')))
    table=['# Isolated loop repeatability','',
           'Positive values mean less wall time for RAPTOR. Each case has 40 paired rounds. The 95% intervals resample 20 complete two-round blocks 5,000 times, preserving the alternating order. These descriptive per-case intervals have no multiple-test correction. A lead also needs the same direction in both halves.','',
           '| Loop | Bytes per plane | Saved | 95% interval | First half | Second half | Lead |',
           '|---|---:|---:|---:|---:|---:|---|']
    for app,n in sorted({(r['app'],r['plane_bytes']) for r in rows}):
        group=[r for r in rows if (r['app'],r['plane_bytes'])==(app,n)]
        series=[]
        for key in ('raptor','c'):
            data=sorted((r for r in group if r['variant']==key),key=lambda r:int(r['round']))
            assert [int(r['round']) for r in data]==list(range(40))
            assert all(data[i]['position']!=data[i+1]['position'] for i in range(0,40,2))
            series.append([int(r['wall_ns'])/int(r['iterations']) for r in data])
        def saved(indices):
            x,y=[median(seq[i] for i in indices) for seq in series]
            return (1-x/y)*100
        x=saved(range(40))
        a,b=saved(range(20)),saved(range(20,40))
        stats=sorted(saved([2*k+j for k in rng.choices(range(20),k=20) for j in range(2)]) for _ in range(5000))
        lo,hi=stats[125],stats[4874]
        lead='RAPTOR' if min(a,b,lo)>0 else 'C' if max(a,b,hi)<0 else 'Open'
        table.append(f'| {app} | {n} | {x:+.2f}% | {lo:+.2f} to {hi:+.2f}% | {a:+.2f}% | {b:+.2f}% | {lead} |')
    Path('work/intervals.md').write_text('\n'.join(table)+'\n')
    print('\n'.join(table))

if __name__=='__main__':
    report()
