"""Verify gzip framing, member order, and strict zlib output on diverse inputs."""
import gzip, os, random, subprocess, tempfile, zlib
from pathlib import Path


def execute(name, source, threads, folder='bin'):
    return subprocess.check_output([f'{folder}/{name}-native',source],
        env=dict(os.environ,RAPTOR_THREADS=str(threads)),timeout=90)


def single(raw):
    dec=zlib.decompressobj(31)
    payload=dec.decompress(raw)+dec.flush()
    assert dec.eof and not dec.unused_data
    return payload


def check():
    rng=random.Random(7517)
    with tempfile.TemporaryDirectory(dir='work') as tmp:
        source=Path(tmp)/'input.gz'
        for pairs in (1,3,4,5,7,11,16,31,32,33):
            n=pairs*524288
            # Include stored blocks, very short matches and unequal segment sizes.
            part=rng.randbytes(n//4)
            data=part+bytes(n//4)+(rng.randbytes(133)*(n//266+1))[:n//2]
            source.write_bytes(gzip.compress(data,compresslevel=1,mtime=0))
            strict=execute('gzip',source,1,'reference')
            expected=single(strict)
            members=execute('members',source,1,'reference')
            for threads in (1,2,3,4):
                assert execute('gzip',source,threads)==strict
                assert execute('members',source,threads)==members
                fast=execute('fastgzip',source,threads)
                assert single(fast)==expected
                assert gzip.decompress(fast)==expected
            print('PASS gzip contracts',pairs,'pairs',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Python assertions required')
    check()
