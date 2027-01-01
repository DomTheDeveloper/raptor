"""Time selected library calls in temporary copies of the checked drivers."""
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import random
import shutil
from statistics import median
import subprocess as sp
import tempfile

from speedbench import allapps, cases, digest, source, output_key, validate

# Every site runs outside the other timed calls. The gzip writer returns void.
sites = [
    ('SQL step', [('sql.c','sqlite3_step(q)')]),
    ('FFmpeg load', [('av.c','load_video()')]),
    ('PNG unpack', [('lookahead.h','unpack_plane(&s,packet,k,packed)')]),
    ('Map and digest', [('lookahead.h','pair(v,p->hashes+i)')]),
    ('Stream inflate', [('gzinput.h','inflate(z,Z_NO_FLUSH)')]),
    ('Tokenize', [('gz.c','tokenize(&s->out,p,n)')]),
    ('Block flush', [('strict.c','_tr_flush_block(d,b->stored?(char*)b->raw:NULL,b->length,b->last)')]),
    ('Early inflate', [(f,'inflate_early(e,&producer)' if f=='segments.h'
                        else 'inflate_early(&e,&producer)') for f in ('segments.h','release.h')]),
    ('Encode', [('segments.h','write_job(j->compressor,j->data,j->n,j->out,cap,j->last)'),
                ('members.c','libdeflate_gzip_compress(m->compressor,m->input,2*n,m->output,m->cap)')])
]
names = ['Process']+[name for name,_ in sites]


def build(root):
    # The compiler finds adapters relative to its own executable. Leave the
    # working tree and all four scored executables per workload untouched.
    v = root/'raptor/verified'
    io = v/'io'
    v.mkdir(parents=True)
    (root/'upstream').symlink_to(Path('upstream').resolve())
    (root/'raptor/checker').symlink_to(Path('raptor/checker').resolve())
    shutil.copy2('raptor/verified/kernel',v)
    shutil.copytree('raptor/verified/io',io,ignore=shutil.ignore_patterns('*.rti'))
    with (io/'contract.h').open('a') as f:
        f.write('\n'+Path('labs/phases.h').read_text())
    for i,(name,calls) in enumerate(sites):
        for file,expr in calls:
            target = io/file
            text = target.read_text()
            assert text.count(expr)==1, (file,expr)
            timed = f'({expr},0)' if name=='Block flush' else expr
            target.write_text(text.replace(expr,f'RP_TIME({i},{timed})'))
    for app in allapps+['members']:
        sp.run([v/'kernel','programs/'+app+'.rap',root/app,'--pipeline'],
               env=dict(os.environ,RAPTOR_SPECIALIZE='1'),check=True)


def measure(root):
    manifest = json.loads(Path('work/machine.json').read_text())
    assert sorted(os.sched_getaffinity(0))==manifest['cpus']
    rng = random.Random(9845)
    jobs = cases.copy()
    with open('work/phases.csv','w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['app','dataset','round',*names])
        for i in range(12):
            rng.shuffle(jobs)
            for app,d in jobs:
                src = source(app,d)
                assert digest(src)==manifest['inputs'][src]
                p = sp.run([root/app,src],capture_output=True,check=True,timeout=30)
                validate(app,d,p.stdout)
                assert sha256(p.stdout).hexdigest()==manifest['outputs'][output_key(app,d,2)]
                marks = [line.split()[1:] for line in p.stderr.splitlines()
                         if line.startswith(b'RAPTOR_CPU_NS ')]
                assert len(marks)==1 and len(marks[0])==len(names)
                writer.writerow([app,d,i,*map(int,marks[0])])


def report():
    with open('work/phases.csv') as f:
        rows = list(csv.DictReader(f))
    lines = ['# Diagnostic CPU time','',
             'Twelve additional instrumented runs per input. Times are medians in milliseconds. Each call uses the thread CPU clock. Worker times accumulate across threads, so the table cannot establish the elapsed time saved by removing a stage. The process clock includes all threads and other work. The probes add overhead. None of these runs count toward the score.','',
             'PNG unpack and map with digest cover the speculative preview. The FFmpeg load includes dynamic linking and symbol resolution. Early inflate includes checksum and release callbacks. Block flush excludes frequency counting. Only selected calls are instrumented. The raw CSV uses nanoseconds.','',
             '| Input | Process CPU | Largest measured stage | CPU ms | Second stage | CPU ms |',
             '|---|---:|---|---:|---|---:|']
    for a,d in cases:
        group = [r for r in rows if (r['app'],r['dataset'])==(a,d)]
        assert sorted(int(r['round']) for r in group)==list(range(12))
        ms = {k:median(int(r[k]) for r in group)/1e6 for k in names}
        top = sorted((k for k in names[1:] if ms[k]),key=ms.get,reverse=True)
        assert top
        line = f"| {a}-{d} | {ms['Process']:.2f} |"
        for k in top[:2]:
            line += f' {k} | {ms[k]:.2f} |'
        if len(top)==1:
            line += ' — | — |'
        lines.append(line)
    Path('work/phases.md').write_text('\n'.join(lines)+'\n')
    print('\n'.join(lines[-len(cases):]))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    with tempfile.TemporaryDirectory(dir='work') as tmp:
        root = Path(tmp).resolve()
        build(root)
        measure(root)
        report()
