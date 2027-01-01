"""Independent two-build rerun of every current head-to-head comparison."""
from speedbench import P, binary, cases, digest, source, probe, output_key, validate
from statistics import median, geometric_mean
import csv, json, os, random, subprocess


def run():
    manifest = json.loads(P('work/machine.json').read_text())
    assert sorted(os.sched_getaffinity(0)) == manifest['cpus']
    for a,d in cases:
        src = source(a,d)
        assert digest(src) == manifest['inputs'][src]
        for k in (2,3):
            path = binary(a,k)
            assert digest(path) == manifest['programs'][path]['sha256']
            validate(a,d,subprocess.check_output([path,src]))
    rng = random.Random(732021)
    out = P('work/confirm.out')
    with open('work/confirm.csv','w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['app','dataset','round','position','variant','wall_ms'])
        for block in range(20):
            tasks = cases.copy()
            rng.shuffle(tasks)
            for a,d in tasks:
                first = rng.randrange(2)
                for j in range(4):
                    for pos in range(2):
                        idx = 2 + (first ^ int(j in (1,2)) ^ pos)
                        with out.open('wb') as dest:
                            t = probe([binary(a,idx),source(a,d)],'confirm',dest)
                        assert digest(out) == manifest['outputs'][output_key(a,d,idx)]
                        writer.writerow([a,d,4*block+j,pos,'raptor' if idx==2 else 'c',t['wall_ms']])
            f.flush()
            print('PASS confirmation block',block+1,flush=True)


def report():
    with open('work/confirm.csv') as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==80*2*len(cases)
    data = {}
    for a,d in cases:
        runs = [r for r in rows if (r['app'],r['dataset'])==(a,d)]
        series = []
        for v in ('raptor','c'):
            subset = [r for r in runs if r['variant']==v]
            assert [int(r['round']) for r in subset]==list(range(80))
            pos = [int(r['position']) for r in subset]
            assert all(sorted(pos[i:i+4])==[0,0,1,1] for i in range(0,80,4))
            series.append([float(r['wall_ms']) for r in subset])
        data[a+'-'+d] = series

    def sample(indices):
        times = [(median(x[i] for i in indices),median(y[i] for i in indices))
                 for x,y in data.values()]
        times.append(tuple(geometric_mean(t[j] for t in times) for j in (0,1)))
        return [(x,y,100*(1-x/y)) for x,y in times]

    rng = random.Random(314592)
    full,first,last = [sample(i) for i in (range(80),range(40),range(40,80))]
    draws = [sample([4*b+j for b in rng.choices(range(20),k=20) for j in range(4)])
             for _ in range(5000)]
    lines = ['# Separate head-to-head rerun','',
             'Only the two current builds run here. Every case has 80 new paired rounds in 20 shuffled blocks. Within each block the first build follows ABBA or BAAB, chosen at random. The timing and output checks match the four-build experiment. Positive percentages favor RAPTOR. Intervals use 5,000 paired block bootstrap draws. A lead needs the same direction in both halves and an interval excluding zero. The final row uses geometric means.','',
             '| Case | RAPTOR ms | C ms | Time saved | 95% interval | First half | Second half | Lead |',
             '|---|---:|---:|---:|---:|---:|---:|---|']
    scores = {}
    for i,key in enumerate([*data,'Suite']):
        x,y,delta = full[i]
        a,b = first[i][2],last[i][2]
        values = sorted(s[i][2] for s in draws)
        lo,hi = values[125],values[4874]
        win = 'RAPTOR' if min(lo,a,b)>0 else 'C' if max(hi,a,b)<0 else 'Open'
        scores[key] = (delta, win)
        lines.append(f'| {key} | {x:.2f} | {y:.2f} | {delta:+.2f}% | {lo:+.2f}% to {hi:+.2f}% | {a:+.2f}% | {b:+.2f}% | {win} |')
    P('work/confirm.md').write_text('\n'.join(lines)+'\n')
    return scores


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    run()
    report()
