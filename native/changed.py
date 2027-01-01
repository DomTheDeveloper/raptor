"""Separate actual compiler changes from repeat measurements of identical programs."""
import csv
import json
import random
from statistics import geometric_mean, median

from speedbench import P, binary, cases, labels


def report():
    meta = json.loads(P('work/machine.json').read_text())
    n = 4 * meta['blocks']
    programs = meta['programs']
    with P('work/runs.csv').open() as f:
        data = list(csv.DictReader(f))
    assert len(data) == n*len(cases)*len(labels)
    lines = ['# Changes by executable digest', '',
             'Each comparison uses RAPTOR before and after in the four-build experiment. '
             'The grouping uses SHA-256 alone. Positive numbers mean less time. '
             'The 95% intervals use 5,000 resamples of entire four-round blocks, '
             'with the same draws across all inputs. Each input contributes equally to '
             'the geometric mean of its median time ratio. These descriptive comparisons '
             'have no multiple-testing adjustment.', '',
             '| RAPTOR executable | Inputs | Metric | Time saved | 95% interval |',
             '|---|---:|---|---:|---:|']
    for changed in (True, False):
        group = [(a,d) for a,d in cases if
                 (programs[binary(a,0)]['sha256'] != programs[binary(a,2)]['sha256']) == changed]
        if not group:
            continue
        name = 'Changed' if changed else 'Identical'
        for metric, title in [('wall_ms','Elapsed'),('cpu_ms','Total CPU')]:
            pairs = []
            for a,d in group:
                pair = []
                for v in ('prior','raptor'):
                    rows = {int(r['round']):float(r[metric]) for r in data
                            if (r['app'], r['dataset'], r['variant']) == (a,d,v)}
                    assert set(rows) == set(range(n))
                    pair.append([rows[i] for i in range(n)])
                pairs.append(pair)

            def saved(indices):
                return 100*(1-geometric_mean(
                    median(new[i] for i in indices)/median(old[i] for i in indices)
                    for old,new in pairs))

            rng = random.Random(84710)
            samples = sorted(saved([4*b+j for b in rng.choices(range(n//4),k=n//4)
                                    for j in range(4)]) for _ in range(5000))
            lines.append(f'| {name} | {len(group)} | {title} | {saved(range(n)):+.2f}% | '
                         f'{samples[125]:+.2f}% to {samples[4874]:+.2f}% |')
    body = '\n'.join(lines)+'\n'
    P('work/changed.md').write_text(body)
    print(body)


if __name__ == '__main__':
    report()
