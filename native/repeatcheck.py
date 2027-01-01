"""Cross-check two measured runs and flag byte-identical controls."""
from collections import Counter
import csv
import json
from statistics import median

import confirm
from speedbench import P, binary, cases, labels


def report():
    primary = json.loads(P('work/summary.json').read_text())
    manifest = json.loads(P('work/machine.json').read_text())
    programs = manifest['programs']
    with open('work/runs.csv') as f:
        rows = list(csv.DictReader(f))
    assert manifest['blocks'] == 20 and len(rows) == 3520
    second = confirm.report()
    lines = ['# End-to-end repeatability', '',
             'A positive percentage means less elapsed time for RAPTOR against current hand-tuned C. A repeatable lead requires the same winner in both experiments, both halves of each experiment in agreement, and both 95% block bootstrap intervals clear of zero. A matching executable digest means that the measured difference from the prior build reflects run variability.', '',
             '| Input | RAPTOR binary | C binary | Primary | Rerun | Primary lead | Rerun lead | Repeatable lead |',
             '|---|---|---|---:|---:|---|---|---|']
    leads = Counter()
    counts = [Counter(), Counter()]
    noise = []
    for app, data in cases:
        key = app+'-'+data
        case = primary[key]
        for v in labels:
            subset = [float(r['wall_ms']) for r in rows
                      if (r['app'],r['dataset'],r['variant']) == (app,data,v)]
            assert len(subset) == 80 and median(subset) == case[v]['wall_ms']
        same = [programs[binary(app,i)] == programs[binary(app,i+2)] for i in range(2)]
        if same[0]:
            noise.append(abs(case['vs_prior'][0]))
        status = ['Same' if b else 'Changed' for b in same]
        x, a = case['vs_c'][0], case['lead']
        y, b = second[key]
        for tally, delta in zip(counts, [x,y]):
            tally['RAPTOR' if delta>0 else 'C' if delta<0 else 'Tie'] += 1
        lead = a if a == b else 'Open'
        leads[lead] += 1
        lines.append(f'| {key} | {status[0]} | {status[1]} | {x:+.2f}% | {y:+.2f}% | {a} | {b} | {lead} |')
    for name, result in zip(['Primary medians', 'Rerun medians', 'Repeatable leads'], [*counts,leads]):
        lines.extend(['', f"{name} gave RAPTOR {result['RAPTOR']} and C {result['C']}, with {result['Open'] + result['Tie']} unresolved."])
    if noise:
        lines.extend(['', f'Across the {len(noise)} unchanged RAPTOR cases, the median absolute shift from prior RAPTOR was {median(noise):.2f}% and the largest was {max(noise):.2f}%. These shifts describe this run only.'])
    P('work/repeat.md').write_text('\n'.join(lines)+'\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    report()
