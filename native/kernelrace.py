"""Measure checked native loops without the shared application libraries."""
import csv, os, statistics, struct, subprocess as sp, tempfile
from pathlib import Path

from common import build_cmd

def measure():
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    jobs = [('sqlite','sql',1,[16384,16385]),('video','av',2,[3840]),
            ('gzip','gzword',3,[262144]),('members','members',4,[262144]),
            ('fastgzip','fastgz',5,[262144])]
    with tempfile.TemporaryDirectory(dir='work') as root, open('work/kernels.csv','wb') as out:
        d=Path(root)
        out.write(b'app,plane_bytes,round,position,variant,iterations,wall_ns,cpu_ns\n')
        out.flush()
        for app,adapter,index,lengths in jobs:
            exe = Path('bin/'+app+'-native')
            image = Path('raptor/verified/io/'+adapter+'.rti').read_bytes()
            offset=struct.unpack_from('<I',image,16)[0]
            if exe.read_bytes()[offset:offset+4] != bytes.fromhex('f30f1efa'):
                raise RuntimeError('Kernel entry missing')
            # Extract the same 448-byte code slot as steps.py. The loop has
            # no external relocations. Preserve the original bounds checks.
            asm=d/'loop.S'
            asm.write_text(f'.text\n.p2align 5\n.globl native_loop\nnative_loop:\n.incbin "{exe}",{offset},448\n.section .note.GNU-stack,"",@progbits\n')
            flags=build_cmd('gzip' if app=='members' else app,'hand','unused')
            flags=flags[:flags.index('labs/manual.c')]
            flags=[('-DAPP='+str(index)) if s.startswith('-DAPP=') else s for s in flags]
            sp.run([*flags,'-Draptor_fold=manual_loop','-Draptor_inplace=manual_loop',
                    '-c','labs/manual.c','-o',d/'manual.o'],check=True)
            sp.run(['gcc','-O3','labs/kernelrace.c',asm,d/'manual.o','-o',d/'compare'],check=True)
            for n in lengths:
                sp.run([d/'compare',app,str(n),str(int(app=='video'))],stdout=out,check=True)

def report():
    with open('work/kernels.csv') as f:
        rows=list(csv.DictReader(f))
    table=['# Isolated byte loops','',
           'Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.', '',
           '| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |',
           '|---|---:|---:|---:|---:|---:|---:|---:|']
    for app,n in sorted({(r['app'],r['plane_bytes']) for r in rows}):
        group=[r for r in rows if (r['app'],r['plane_bytes'])==(app,n)]
        line = f'| {app} | {n} |'
        for mode in ('wall_ns','cpu_ns'):
            medians=[]
            for key in ['raptor','c']:
                times=[int(r[mode])/int(r['iterations']) for r in group if r['variant']==key]
                if len(times)!=40:
                    raise ValueError('missing measurement')
                medians.append(statistics.median(times))
            line += ' %.1f | %.1f | %.3f× |'%(*medians,medians[1]/medians[0])
            print(app,n,mode,'RAPTOR %.1f C %.1f ratio %.3f'%(*medians,medians[1]/medians[0]))

        table.append(line)
    Path('work/loops.md').write_text('\n'.join(table)+'\n')

if __name__=='__main__':
    measure()
    report()
