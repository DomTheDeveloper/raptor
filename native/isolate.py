"""Attribute changes to emitted code and packet lookahead, outside the score."""
import csv
import os
from pathlib import Path
import random
from statistics import median
import struct
import subprocess as sp
import tempfile

from common import build_cmd, probe
from speedbench import source, validate


def loops(d, writer):
    jobs = [('sqlite','sql',[16384,16385]),('video','av',[3840]),
            ('gzip','gzword',[262144]),('members','members',[262144]),
            ('fastgzip','fastgz',[262144])]
    mask = os.sched_getaffinity(0)
    os.sched_setaffinity(0,{min(mask)})
    try:
        for app,adapter,lengths in jobs:
            assembly = ['.text']
            for tree,folder,symbol in [('raptor','bin','native_loop'),
                                       ('overlap','reference','manual_loop')]:
                exe = Path(folder,app+'-native')
                image = Path(tree,'verified/io',adapter+'.rti').read_bytes()
                assert image[:8]==b'RIMAGE03'
                offset = struct.unpack_from('<I',image,16)[0]
                assert exe.read_bytes()[offset:offset+4]==bytes.fromhex('f30f1efa')
                assembly += ['.p2align 5','.globl '+symbol,symbol+':',
                             f'.incbin "{exe}",{offset},448']
            assembly.append('.section .note.GNU-stack,"",@progbits')
            asm = d/'loops.S'
            asm.write_text('\n'.join(assembly)+'\n')
            extra=['-DPRIOR_REVERSED'] if app=='gzip' else []
            sp.run(['gcc','-O3',*extra,'labs/kernelrace.c',asm,'-o',d/'pair'],check=True)
            for n in lengths:
                # Use the ordinary guard and equality checks. The second
                # symbol now names the previous RAPTOR loop instead of C.
                data = sp.check_output([d/'pair',app,str(n),str(int(app=='video'))],text=True)
                for row in csv.reader(data.splitlines()):
                    a,length,r,pos,v,it,wall,cpu = row
                    assert a==app and int(length)==n and v in ('raptor','c')
                    writer.writerow([a+'-'+length,'ns',r,pos,'current' if v=='raptor' else 'prior',
                                     int(wall)/int(it),int(cpu)/int(it)])
    finally:
        os.sched_setaffinity(0,mask)


def preview(d, writer):
    # Compile the same hand-written loop with the current adapter in both
    # positions. Only the RP_AHEAD bit of the video schedule differs.
    variants = [('enabled',d/'ahead'),('disabled',d/'serial-load')]
    for label,exe in variants:
        cmd = build_cmd('video','hand',exe)
        if label=='disabled':
            cmd.insert(1,'-DPRIOR_STAGE')
        sp.run(cmd,check=True)
    rng = random.Random(68117)
    for dataset in ('base','fresh','long'):
        src = source('video',dataset)
        expected = sp.check_output(['bin/video-native',src])
        validate('video',dataset,expected)
        for _,exe in variants:
            assert sp.check_output([exe,src])==expected
        order = [0,1]*10
        rng.shuffle(order)
        for block,start in enumerate(order):
            for j in range(2):
                for pos in range(2):
                    label,exe = variants[start^j^pos]
                    target = d/'output'
                    with target.open('wb') as dest:
                        t = probe([exe,src],'lookahead',dest)
                    assert target.read_bytes()==expected
                    writer.writerow(['lookahead-'+dataset,'ms',2*block+j,pos,label,
                                     t['wall_ms'],t['cpu_ms']])


def report():
    with open('work/isolate.csv') as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==720
    lines = ['# Isolating the changes','',
             'The six loop tests compare the two RAPTOR compilers on the same buffers on one CPU. Units are nanoseconds per call. The three lookahead tests compare the current C control with only the RP_AHEAD bit disabled or enabled on four CPUs. These include process startup, FFmpeg demuxing, hashing and stdout. Units are milliseconds per process.','',
             'Each row uses 40 matched rounds. Positive percentages mean less elapsed time with the change. Intervals resample complete two-round blocks 5,000 times. These diagnostic runs do not enter the eleven-case score.','',
             '| Case | Unit | Before | After | Time saved | 95% interval | CPU before | CPU after |',
             '|---|---|---:|---:|---:|---:|---:|---:|']
    rng = random.Random(77013)
    for case in dict.fromkeys(r['case'] for r in rows):
        sample = [r for r in rows if r['case']==case]
        unit = sample[0]['unit']
        variants = ('prior','current') if unit=='ns' else ('disabled','enabled')
        data = [[r for r in sample if r['version']==v] for v in variants]
        for seq in data:
            assert [int(r['round']) for r in seq]==list(range(40))
            assert all(seq[i]['position']!=seq[i+1]['position'] for i in range(0,40,2))
        before,after = [[float(r['wall']) for r in seq] for seq in data]
        cpu0,cpu1 = [median(float(r['cpu']) for r in seq) for seq in data]
        def saved(ids):
            return 100*(1-median(after[i] for i in ids)/median(before[i] for i in ids))
        draws = sorted(saved([2*i+j for i in rng.choices(range(20),k=20) for j in range(2)])
                       for _ in range(5000))
        lines.append(f'| {case} | {unit} | {median(before):.2f} | {median(after):.2f} | {saved(range(40)):+.2f}% | {draws[125]:+.2f}% to {draws[4874]:+.2f}% | {cpu0:.2f} | {cpu1:.2f} |')
    Path('work/isolate.md').write_text('\n'.join(lines)+'\n')
    print('\n'.join(lines))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    with tempfile.TemporaryDirectory(dir='work') as tmp:
        with open('work/isolate.csv','w',newline='') as f:
            writer = csv.writer(f,lineterminator='\n')
            writer.writerow(['case','unit','round','position','version','wall','cpu'])
            loops(Path(tmp),writer)
            preview(Path(tmp),writer)
    report()
