"""Separate adaptive scheduling from packed Huffman writes using one C map."""
import csv
import json
import os
import random
from statistics import median
import tempfile

from common import P, build_cmd, digest, probe, sp
from speedbench import source
from scalecheck import build


def measure(root):
    meta = json.loads(P('work/machine.json').read_text())
    assert sorted(os.sched_getaffinity(0)) == meta['cpus']
    # Relink the current queue with the ordinary zlib bit writer. Include
    # both endpoints exactly as built for the original comparison.
    original = root/'plain.o'
    sp.run(['ld','-r','raptor/verified/io/strict.o','raptor/verified/io/word-zutil.o',
            'tokens/verified/io/word-trees.o','-o',original],check=True)
    paths = []
    for name,obj,adaptive in [
            ('prior','tokens/verified/io/gzword.o',False),
            ('adaptive',original,True),
            ('packed','raptor/verified/io/gzword.o',False),
            ('both','raptor/verified/io/gzword.o',True)]:
        path = root/name
        cmd = build_cmd('gzip','hand',path)
        cmd[cmd.index('raptor/verified/io/gzword.o')] = obj
        if not adaptive:
            cmd.insert(1,'-DPRIOR_TOKENS')
        sp.run(cmd,check=True)
        paths.append(path)
    assert digest(paths[0]) == meta['programs']['reference/gzip-hand']['sha256']
    assert digest(paths[3]) == meta['programs']['bin/gzip-hand']['sha256']
    fixtures = {name:(source('gzip',name),meta['outputs']['gzip-'+name]) for name in ('base','fresh')}
    scale = json.loads(P('work/scale.json').read_text())
    for name, data in [('frames',P('work/fresh.gray').read_bytes()),
                       ('pages',P('work/tiles.db').read_bytes()[:8<<20])]:
        result = build(root/name,data)
        assert list(result) == scale[name]
        fixtures[name] = (root/name,result[2])
    out = root/'out'
    rng = random.Random(71327)
    with open('work/control.csv','w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['dataset','round','position','variant','wall_ms','cpu_ms'])
        for block in range(10):
            for name in rng.sample(list(fixtures),4):
                src,expected = fixtures[name]
                order = rng.sample(paths,4)
                for j in range(4):
                    for pos,k in enumerate((0,1,3,2)):
                        exe = order[(j+k)%4]
                        with out.open('wb') as dest:
                            t = probe([exe,src],'controls',dest)
                        assert digest(out) == expected
                        writer.writerow([name,4*block+j,pos,exe.name,t['wall_ms'],t['cpu_ms']])
            f.flush()
            print('PASS gzip controls',block+1,flush=True)


def report():
    with open('work/control.csv') as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==640
    for name in ('base','fresh','frames','pages'):
        for v in ('prior','adaptive','packed','both'):
            sample = [r for r in rows if r['dataset']==name and r['variant']==v]
            assert [int(r['round']) for r in sample]==list(range(40))
            assert all(sorted(int(r['position']) for r in sample[i:i+4])==list(range(4))
                       for i in range(0,40,4))
            print(name,v,*(round(median(float(r[k]) for r in sample),2)
                           for k in ('wall_ms','cpu_ms')))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    with tempfile.TemporaryDirectory(dir='work') as folder:
        measure(P(folder))
    report()
