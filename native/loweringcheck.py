"""Exercise alternative graphs and byte replay outside the timed inputs."""
from pathlib import Path
import gzip
import os
import random
import sqlite3
import subprocess as sp
import tempfile
import zlib


def reduction(d):
    src=Path('programs/sqlite.rap').read_text()
    database=d/'cases.db'
    db=sqlite3.connect(database)
    db.execute('create table tiles(batch integer,a blob,b blob)')
    a=bytes(i>>8 for i in range(65536))
    b=bytes(i&255 for i in range(65536))
    db.execute('insert into tiles values(?,?,?)',(0,a,b))
    db.commit()
    db.close()
    source=d/'fold.rap'
    cases=[
        ('min(a[j],b[j])','max(a[j],b[j])','2->0',sum(abs(x-y) for x,y in zip(a,b))),
        ('a[j]','max(a[j],b[j])','1->1',sum(max(x,y)-x for x,y in zip(a,b))),
    ]
    for lo,hi,ops,want in cases:
        program=src.replace('midpoint(min(a[j],b[j]),mid[j])',lo)
        program=program.replace('midpoint(max(a[j],b[j]),mid[j])',hi)
        program=program.replace('    var mid: u8[=262144] = 0\n','')
        program=program.replace('    for i in range(n):\n        mid[i] = midpoint(a[i],b[i])\n','')
        source.write_text(program)
        result=sp.run(['raptor/raptorc',source,'--pipeline',d/'fold'],capture_output=True)
        assert result.returncode==0 and ('operations='+ops).encode() in result.stderr,result.stderr
        assert sp.check_output([d/'fold',database])==f'0 1 {want}\n'.encode()
    print('PASS ordering removed for symmetric reduction and retained for asymmetric reduction')


def compressions(d):
    rng=random.Random(31917)
    input_file=d/'payload.gz'
    for i in range(12):
        n=524288*(8+i%5)
        period=[3,8,259,32767,32768,65536][i%6]
        part=rng.randbytes(period)
        data=bytearray((part*(n//period+1))[:n])
        for j in range(i+1,n,751+i):
            data[j]=rng.randrange(256)
        # Vary the source coding and the dictionary across block boundaries.
        z=zlib.compressobj(1+i%9,zlib.DEFLATED,31)
        stream=z.compress(data[:n//2])+z.flush(zlib.Z_SYNC_FLUSH)+z.compress(data[n//2:])+z.flush()
        input_file.write_bytes(stream)
        for app in ('gzip','members'):
            expected=sp.check_output(['reference/'+app+'-native',input_file],timeout=45)
            for nthreads in (2,4):
                current=sp.check_output(['bin/'+app+'-native',input_file],
                    env=dict(os.environ,RAPTOR_THREADS=str(nthreads)),timeout=45)
                assert current==expected,(i,app,nthreads)
        current=sp.check_output(['bin/fastgzip-native',input_file],timeout=45)
        decoder=zlib.decompressobj(31)
        assert decoder.decompress(current)+decoder.flush()==gzip.decompress(expected)
        assert decoder.eof and not decoder.unused_data
        for index in (-8,-3):
            corrupt=bytearray(stream)
            corrupt[index]^=1
            input_file.write_bytes(corrupt)
            check=sp.run(['bin/members-native',input_file],capture_output=True,timeout=45)
            assert check.returncode==3
    print('PASS 12 varied gzip inputs, exact strict and member replay, single fast stream, bad trailers')


def strict_boundaries(d):
    # Compare to the host's zlib on both sides of the queue threshold.
    # These include high entropy stored blocks and very long matches.
    rng=random.Random(913753)
    template=Path('programs/gzip.rap').read_text()
    src=d/'strict.rap'
    exe=d/'strict'
    archive=d/'input.gz'
    for i,width in enumerate((65535,65536,65537,131073,262143)):
        program=template.replace('inflate gzip 262144','inflate gzip '+str(width))
        if i%2:
            program=program.replace('planes 1 0','planes 0 1')
        src.write_text(program)
        sp.run(['raptor/raptorc',src,'--pipeline',exe],check=True)
        x=rng.randbytes(width)
        y=rng.randbytes(width)
        low=bytes((3*min(a,b)+max(a,b)+3)//4 for a,b in zip(x,y))
        high=bytes((min(a,b)+3*max(a,b)+3)//4 for a,b in zip(x,y))
        pair=high+low if i%2 else low+high
        payload=(x+y)*3+bytes(4*width)
        encoder=zlib.compressobj(1,zlib.DEFLATED,31)
        expected=encoder.compress(pair*3+bytes(4*width))+encoder.flush()
        cut=width+7
        archive.write_bytes(gzip.compress(payload[:cut])+gzip.compress(payload[cut:]))
        for workers in (1,2,3,4):
            got=sp.check_output([exe,archive],env=dict(os.environ,RAPTOR_THREADS=str(workers)),timeout=30)
            assert got==expected,(width,workers)
    print('PASS strict output against system zlib at five queue boundaries, both orders and 1–4 lanes')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Python assertions required')
    with tempfile.TemporaryDirectory(dir='work') as folder:
        reduction(Path(folder))
        compressions(Path(folder))
        strict_boundaries(Path(folder))
