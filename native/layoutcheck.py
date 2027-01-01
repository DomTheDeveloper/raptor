"""Prove the compiler gates swapping on both results and check mixed streams."""
import gzip
import os
from pathlib import Path
import struct
import subprocess as sp
import tempfile
import zlib

import numpy as np


def check(d):
    image = Path('raptor/verified/io/gzword.rti').read_bytes()
    offset = struct.unpack_from('<I',image,20)[0]
    src = Path('programs/gzip.rap').read_text()
    rng = np.random.default_rng(114593)
    n = 65537
    # Alternate easy and hard pairs across several queue wraps. Include a
    # gzip member boundary inside a pair, resetting zlib's byte counter.
    raw = rng.integers(0,256,(12,2,n),dtype=np.uint8)
    raw[::2,0,:] = np.arange(6,dtype=np.uint8)[:,None]
    raw[::2,1,:] = 213
    payload = raw.tobytes()
    data = d/'mixed.gz'
    cut = n*9+23
    data.write_bytes(gzip.compress(payload[:cut],1)+gzip.compress(payload[cut:],1))
    a,b = raw.astype(np.uint16).transpose(1,0,2)
    mid = (a+b+1)//2
    program,exe = d/'layout.rap',d/'layout'
    for asymmetric in range(4):
        code = src.replace('inflate gzip 262144','inflate gzip '+str(n))
        x,y = np.minimum(a,b),np.maximum(a,b)
        if asymmetric & 1:
            code = code.replace('min(a[j],b[j])','a[j]')
            x = a
        if asymmetric & 2:
            code = code.replace('max(a[j],b[j])','b[j]')
            y = b
        lo,hi = (x+mid+1)//2,(y+mid+1)//2
        for reverse in (False,True):
            program.write_text(code.replace('planes 1 0','planes 0 1') if reverse else code)
            sp.run(['raptor/raptorc',program,'--pipeline',exe],check=True,capture_output=True)
            policy = struct.unpack_from('<I',exe.read_bytes(),offset+332)[0]
            assert policy == (32 if asymmetric else 32|512), (asymmetric,policy)
            ordered = (hi,lo) if reverse else (lo,hi)
            expected = np.stack(ordered,axis=1).astype(np.uint8).tobytes()
            enc = zlib.compressobj(1,zlib.DEFLATED,31)
            want = enc.compress(expected)+enc.flush()
            for threads in ('1','2','3','4'):
                got = sp.check_output([exe,data],env=dict(os.environ,RAPTOR_THREADS=threads),timeout=30)
                assert got == want,(asymmetric,reverse,threads)
    print('PASS layout policy and exact zlib bytes on 32 mixed-stream runs, both output orders and 1–4 lanes')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    with tempfile.TemporaryDirectory(dir='work') as tmp:
        check(Path(tmp))
