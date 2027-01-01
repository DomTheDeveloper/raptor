"""Compare the actual queued raw parser against the host zlib encoder."""
import os
from pathlib import Path
import random
import subprocess as sp
import tempfile
import zlib


def samples():
    rng = random.Random(661825)
    for n in (0, 1, 2, 3, 4, 7, 8, 9, 257, 258, 259, 261, 262, 263,
              16382, 16383, 16384, 32767, 32768, 32769, 65273, 65274,
              65535, 65536, 65537, 131071, 131072, 131073, 524287, 524288):
        yield rng.randbytes(n)
        yield (b'abcabca' * (n // 7 + 1))[:n]
    for offset in (3, 4, 5, 8, 257, 258, 259, 32505, 32506, 32507, 32768):
        pattern = rng.randbytes(offset)
        yield (pattern * (262144 // offset + 1))[:262144]
    # The same 15-bit key with different match lengths exercises the probe
    # limit and tie ordering. Alternate with incompressible stored blocks.
    for i in range(18):
        parts = [b'abc' + bytes([j]) * (j + i) for j in range(1, 10)]
        yield (b''.join(rng.choices(parts, k=8192)) + rng.randbytes(65535)) * 3


def check(exe):
    env = dict(os.environ, RAPTOR_THREADS='3')
    env.pop('RAPTOR_SMALL', None)
    total = 0
    for i, payload in enumerate(samples()):
        encoder = zlib.compressobj(1, zlib.DEFLATED, -15, 8)
        expected = encoder.compress(payload) + encoder.flush()
        for step in (524288, (1, 7, 257, 261, 32767, 65536)[i % 6]):
            got = sp.check_output([exe, str(step)], env=env, input=payload, timeout=30)
            if got != expected:
                raise ValueError((i, len(payload), step, len(expected), len(got)))
            total += 1
    print('PASS', total, 'queued raw deflate streams matched zlib', zlib.ZLIB_RUNTIME_VERSION)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir='work') as folder:
        exe = Path(folder) / 'tokens'
        sp.run(['gcc', '-pthread', '-std=gnu11', '-march=native', '-O3',
                '-DHAVE_HIDDEN', '-fvisibility=hidden', 'labs/tokens.c',
                'upstream/zlib/zutil.c', 'raptor/verified/io/queue_trees.c', '-lz', '-o', exe],
               check=True)
        check(exe)
