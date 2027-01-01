"""Review wall and CPU time for gzip, retaining whole balanced blocks."""
import csv
from pathlib import Path
import random
from statistics import median


def read(name):
    with open(Path('work', name+'.csv')) as f:
        return list(csv.DictReader(f))


def sequence(rows, variant, key, count):
    sample = [r for r in rows if r['variant']==variant]
    assert [int(r['round']) for r in sample]==list(range(count))
    for start in range(0,count,4):
        assert sorted(int(r['position']) for r in sample[start:start+4])==list(range(4))
    return [float(r[key]) for r in sample]


def estimate(x, y, draws):
    saved = 100*(1-median(y)/median(x))
    intervals = sorted(100*(1-median(y[i] for i in indices)/median(x[i] for i in indices))
                       for indices in draws)
    return f'{saved:+.1f}% ({intervals[125]:+.1f} to {intervals[4874]:+.1f})'


def report():
    rng = random.Random(341779)
    main = [r for r in read('runs') if r['app']=='gzip']
    scale, control = read('scale'), read('control')
    lines = ['# Gzip elapsed time and CPU cost','',
             'Each entry gives median milliseconds. Positive savings favor the new build. Parentheses give the 95% interval from 5,000 paired resamples of four-round blocks. CPU time sums all threads. The scale experiment has only six blocks per input, so treat its intervals as exploratory.','',
             '## RAPTOR before and after','',
             '| Input | Metric | Before | After | Updated C | Saved vs before |',
             '|---|---|---:|---:|---:|---:|']
    control_lines = ['## Hand-tuned C with the two changes separated','',
                     'The two end columns of timings reproduce the primary C executables by SHA-256. Adaptive alone links the new scheduling code to the prior bit writer. Packed alone fixes the output in contiguous order. Each variant ran 40 times per input. Compare within this experiment because it ran separately from the main test.','',
                     '| Input | Metric | Prior | Adaptive alone | Packed alone | Both | Both vs prior |',
                     '|---|---|---:|---:|---:|---:|---:|']
    for name in ('base','fresh','frames','pages'):
        repeated = name in ('base','fresh')
        for is_control in (False,True):
            rows = control if is_control else main if repeated else scale
            count = 40 if is_control else 80 if repeated else 24
            variants = ('prior','adaptive','packed','both') if is_control else ('prior','raptor','c')
            subset = [r for r in rows if r['dataset']==name]
            draws = [[4*b+j for b in rng.choices(range(count//4),k=count//4) for j in range(4)]
                     for _ in range(5000)]
            for key in ('wall_ms','cpu_ms'):
                samples = [sequence(subset,v,key,count) for v in variants]
                times = ' | '.join(f'{median(s):.2f}' for s in samples)
                saved = estimate(samples[0],samples[-1 if is_control else 1],draws)
                metric = 'Wall' if key=='wall_ms' else 'CPU'
                (control_lines if is_control else lines).append(
                    f'| {name} | {metric} | {times} | {saved} |')
    Path('work/gzip.md').write_text('\n'.join(lines+['']+control_lines)+'\n')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    report()
