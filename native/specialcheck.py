"""Exercise generated adapter code on nonbenchmark programs and tails."""
import gzip
import os
from pathlib import Path
import sqlite3
import subprocess as sp
import tempfile
import zlib


def check(d):
    env = dict(os.environ, RAPTOR_SPECIALIZE='1')
    program, exe = d/'changed.rap', d/'changed'

    def build(source):
        program.write_text(source)
        p = sp.run(['raptor/raptorc', program, '--pipeline', exe], env=env,
                   stderr=sp.PIPE, check=True)
        assert b'specialized ' in p.stderr

    # All mask lengths, misaligned blobs, two key groups, renamed columns.
    db = d/'rows.db'
    with sqlite3.connect(db) as con:
        con.execute('CREATE TABLE measurements(id INTEGER, leftv BLOB, rightv BLOB)')
        for n in [*range(1, 129), 65537, 262143, 262144]:
            a = bytes((i*31+n)&255 for i in range(n))
            b = bytes((i*13+7)&255 for i in range(n))
            con.execute('INSERT INTO measurements VALUES(?,?,?)', (n%2, a, b))
    con.close()
    source = Path('programs/sqlite.rap').read_text().replace(
        'tiles batch a b', 'measurements id leftv rightv').replace(
        'sum_by_key 16', 'sum_by_key 2').replace('descending', 'ascending')
    build(source)
    old = d/'plain'
    sp.run(['raptor/raptorc', program, '--pipeline', old], check=True, capture_output=True,
           env=dict(env, RAPTOR_SPECIALIZE='0'))
    result = sp.check_output([exe, db])
    assert result and result == sp.check_output([old, db]) and len(result.splitlines()) == 2
    print('PASS specialized SQL fold on 131 rows including every mask length and the maximum')

    # Independent output oracle for an asymmetric map. Exercise the rolling
    # fallback and whole-pair path, including the last single byte of a tile.
    a, b = bytes(range(256))*256+b'Z', bytes(reversed(range(256)))*256+b'w'
    plane = lambda xs: bytes((x+(x+y+1)//2+1)//2 for x,y in zip(*xs))
    lo, hi = plane((a,b)), plane((b,a))
    data = d/'pairs.gz'
    data.write_bytes(gzip.compress((a+b)*10, compresslevel=1))
    source = Path('programs/gzip.rap').read_text().replace('inflate gzip 262144','inflate gzip 65537')
    source = source.replace('min(a[j],b[j])','a[j]').replace('max(a[j],b[j])','b[j]')
    for sink in ('gzip 1','gzip 6','members 1','fastgzip 1'):
        reverse = sink in ('members 1','gzip 6')
        code = source.replace('deflate gzip 1','deflate '+sink)
        build(code.replace('planes 1 0','planes 0 1') if reverse else code)
        want = (hi+lo if reverse else lo+hi)*10
        for t in ('1','4'):
            out = sp.check_output([exe,data],env=dict(env,RAPTOR_THREADS=t),timeout=30)
            assert gzip.decompress(out) == want
            if sink.startswith('gzip '):
                c = zlib.compressobj(int(sink[-1]),zlib.DEFLATED,31)
                assert out == c.compress(want)+c.flush()
        print('PASS specialized asymmetric map, odd width and 1/4 workers',sink)
    saved = exe.read_bytes()
    for bad in [source.replace('65537','262145'),source.replace('apply transform','apply nope'),
                source.replace('planes 1 0','planes 1 1'),source.replace('return (x+y+1)/2','return 300')]:
        program.write_text(bad)
        p = sp.run(['raptor/raptorc', program, '--pipeline', exe], env=env, capture_output=True)
        assert p.returncode and exe.read_bytes() == saved
    print('PASS four rejected programs preserve the previous executable')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    with tempfile.TemporaryDirectory(dir='work') as tmp:
        check(Path(tmp))
