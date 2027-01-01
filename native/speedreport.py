"""Recompute elapsed-time comparisons from matched rounds in work/runs.csv."""
from speedbench import labels, cases
from pathlib import Path
from statistics import median, geometric_mean
import random, csv, json

rng = random.Random(10081)
rows = list(csv.DictReader(open('work/runs.csv')))
rounds = len(rows)//(len(labels)*len(cases))
assert rounds and rounds%4==0 and len(rows)==len(labels)*rounds*len(cases)
table = ['# Native pipeline measurements', '',
         'Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.', '',
         '| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |',
         '|---|---:|---:|---:|---:|---:|---:|']
heads = ['## Direct RAPTOR and C comparison', '',
         'C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.', '',
         '| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |',
         '|---|---:|---:|---:|---:|---:|---:|']
memory = ['## Resource costs', '',
          'Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.', '',
          '| Input | Median CPU ms | Median peak KiB | Executable bytes |',
          '|---|---:|---:|---:|']
replay = ['## Repeatability against both C builds', '',
          'A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.', '',
          '| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |',
          '|---|---|---|---|---:|']
summary = {}
paired = []


def savings(ref, current):
    def pct(x,y):
        return 100 * (1 - median(y)/median(x))
    sample = []
    for _ in range(5000):
        # Resample balanced blocks together to retain run position and pairing.
        idx = [4*b+j for b in rng.choices(range(rounds//4),k=rounds//4) for j in range(4)]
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
        assert [int(r['round']) for r in seq] == list(range(rounds))
        for start in range(0,rounds,4):
            assert sorted(int(r['position']) for r in seq[start:start+4]) == list(range(4))
    for j in range(rounds):
        assert sorted(int(seq[j]['position']) for seq in series.values()) == list(range(4))
    elapsed = {v:[float(r['wall_ms']) for r in seq] for v,seq in series.items()}
    paired.append(elapsed)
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
    result['raptor_faster_rounds'] = sum(x<y for x,y in zip(elapsed['raptor'],elapsed['c']))
    result['c_faster_rounds'] = sum(x>y for x,y in zip(elapsed['raptor'],elapsed['c']))
    result['rounds'] = rounds
    half = rounds//2
    r,c = elapsed['raptor'],elapsed['c']
    first = median(c[:half])/median(r[:half])
    second = median(c[half:])/median(r[half:])
    heads.append(f"| {key} | {median(r):.2f} | {median(c):.2f} | {median(c)/median(r):.3f}× | {result['raptor_faster_rounds']}/{rounds} | {first:.3f}× | {second:.3f}× |")
    result['half_ratios'] = [first,second]
    def outcome(rkey,ckey):
        x,y = elapsed[rkey],elapsed[ckey]
        halves = [median(y[:half])/median(x[:half]),median(y[half:])/median(x[half:])]
        delta = savings(y,x)
        win = 'RAPTOR' if min(halves)>1 and delta[1]>0 else 'C' if max(halves)<1 and delta[2]<0 else 'Open'
        return dict(halves=halves,saved=delta,lead=win)
    old=outcome('prior','prior-c')
    frozen=outcome('raptor','prior-c')
    result['before']=old
    result['frozen']=frozen
    ci=result['vs_c']
    lead='RAPTOR' if min(first,second)>1 and ci[1]>0 else 'C' if max(first,second)<1 and ci[2]<0 else 'Open'
    result['lead']=lead
    replay.append(f"| {key} | {old['lead']} | {frozen['lead']} | {lead} | {display(frozen['saved'])} |")
    summary[key] = result
Path('work/summary.json').write_text(json.dumps(summary,indent=2)+'\n')
values = list(summary.values())
rw = sum(v['vs_c'][0]>0 for v in values)
cw = sum(v['vs_c'][0]<0 for v in values)
unclear = sum(v['vs_c'][1]<=0<=v['vs_c'][2] for v in values)
rf = sum(v['raptor_faster_rounds'] for v in values)
cf = sum(v['c_faster_rounds'] for v in values)
ratio = geometric_mean(v['raptor']['wall_ms']/v['c']['wall_ms'] for v in values)
prior = geometric_mean(v['raptor']['wall_ms']/v['prior']['wall_ms'] for v in values)
table[2:2] = [
    f"RAPTOR had the lower median on **{rw}** inputs and C on **{cw}**. The 95% intervals included zero on **{unclear} of {len(values)}** inputs.",
    '',
    f"Across {len(values)*rounds} matched pairs, RAPTOR finished first {rf} times and C finished first {cf} times. Exact ties numbered {len(values)*rounds-rf-cf}.",
    '',
    f"The geometric mean of RAPTOR elapsed time divided by C elapsed time was {ratio:.4f}×. Relative to prior RAPTOR it was {prior:.4f}×. Each input receives equal weight.",
    '']
# Resample the same block IDs across all inputs and variants, preserving
# common host conditions within a complete pass over the suite.
def suite(indices):
    return {k:geometric_mean(median(case[k][i] for i in indices) for case in paired)
            for k in labels}

def differences(sample):
    return [100*(1-sample[x]/sample[y]) for x,y in
            [('prior','prior-c'),('raptor','prior'),('c','prior-c'),
             ('raptor','prior-c'),('raptor','c')]]

random_blocks = random.Random(84710)
samples = []
for _ in range(5000):
    blocks = random_blocks.choices(range(rounds//4),k=rounds//4)
    samples.append(differences(suite([4*b+j for b in blocks for j in range(4)])))
overall = ['## Whole suite','',
           'Positive percentages mean the first build took less time. Ratios use the geometric mean of the eleven case medians. The bootstrap resamples the same full blocks for every input and build.','',
           '| Comparison | Time saved | 95% interval | First half | Second half |',
           '|---|---:|---:|---:|---:|']
desc = ('Prior RAPTOR vs prior C','RAPTOR vs prior RAPTOR','C vs prior C',
        'RAPTOR vs prior C','RAPTOR vs C')
full = differences(suite(range(rounds)))
first = differences(suite(range(half)))
last = differences(suite(range(half,rounds)))
for i,name in enumerate(desc):
    values = sorted(x[i] for x in samples)
    overall.append(f'| {name} | {full[i]:+.2f}% | {values[125]:+.2f}% to {values[4874]:+.2f}% | {first[i]:+.2f}% | {last[i]:+.2f}% |')
body = '\n'.join(table+['']+overall+['']+replay+['']+heads+['']+memory)+'\n'
Path('work/results.md').write_text(body)
print(body)
