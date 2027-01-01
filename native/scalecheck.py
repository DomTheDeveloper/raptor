"""Additional strict gzip tests on raw grayscale and high-entropy data."""
import csv
import hashlib
import json
import os
import random
from statistics import median
import tempfile
import zlib

from speedbench import P, binary, digest, labels, probe


def build(path, data):
    import numpy as np
    # Whole 256 KiB plane pairs. Pad the final plane to a full pair.
    data += bytes(-len(data) % 524288)
    inputs = zlib.compressobj(1, zlib.DEFLATED, 31)
    path.write_bytes(inputs.compress(data) + inputs.flush())
    expected = hashlib.sha256()
    outputs = zlib.compressobj(1, zlib.DEFLATED, 31)
    for pair in np.frombuffer(data, dtype=np.uint8).reshape(-1, 2, 262144):
        a, b = pair.astype(np.uint16)
        lo, hi = np.minimum(a, b), np.maximum(a, b)
        for plane in ((3*lo + hi + 3)//4, (lo + 3*hi + 3)//4):
            expected.update(outputs.compress(plane.astype(np.uint8)))
    expected.update(outputs.flush())
    return len(data), digest(path), expected.hexdigest()


def measure(root):
    manifest = json.loads(P('work/machine.json').read_text())
    assert sorted(os.sched_getaffinity(0)) == manifest['cpus']
    paths = [binary('gzip', i) for i in range(4)]
    for path in paths:
        assert digest(path) == manifest['programs'][path]['sha256']
    metadata = {}
    for name, data in [('frames', P('work/fresh.gray').read_bytes()),
                       ('pages', P('work/tiles.db').read_bytes()[:8<<20])]:
        metadata[name] = build(root/name, data)
    P('work/scale.json').write_text(json.dumps(metadata, indent=2)+'\n')
    rng = random.Random(442653)
    out = root/'out'
    with open('work/scale.csv', 'w', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['dataset','round','position','variant','wall_ms','cpu_ms','peak_kib'])
        for block in range(6):
            for name in rng.sample(list(metadata), len(metadata)):
                order = rng.sample(range(4), 4)
                for j in range(4):
                    for pos, k in enumerate((0, 1, 3, 2)):
                        i = order[(j+k) % 4]
                        with out.open('wb') as dest:
                            t = probe([paths[i], root/name], 'scale', dest)
                        assert digest(out) == metadata[name][2], (name, paths[i])
                        writer.writerow([name, 4*block+j, pos, labels[i], t['wall_ms'],
                                         t['cpu_ms'], t['kib']])
            f.flush()
            print('PASS strict scaling block', block+1, flush=True)


def report():
    with open('work/scale.csv') as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 192
    for name in ('frames', 'pages'):
        for v in labels:
            series = [r for r in rows if r['dataset']==name and r['variant']==v]
            assert [int(r['round']) for r in series] == list(range(24))
            assert all(sorted(int(r['position']) for r in series[i:i+4]) == list(range(4))
                       for i in range(0, 24, 4))
            numbers = [median(float(r[k]) for r in series) for k in ('wall_ms','cpu_ms','peak_kib')]
            print(name, v, '%.2f ms wall, %.2f ms CPU, %.0f KiB' % tuple(numbers))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    with tempfile.TemporaryDirectory(dir='work') as folder:
        measure(P(folder))
    report()
