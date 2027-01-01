"""Check a longer clip without packet reuse, separately from the 11 fixed inputs."""
from common import P, sp, probe, stats, random, digest
from speedbench import binary, labels
import numpy as np
import hashlib, csv, tempfile

def generate(d):
    movie=d/'unique.mkv'
    expected=[]
    frame=3840*2160
    # Extend the fresh clip with new pixel values. Compute the oracle
    # from the raw planes, independently of both native implementations.
    with (d/'planes.gray').open('wb') as dest:
        for offset in (0,79,161):
            with open('work/fresh.gray','rb') as src:
                for _ in range(3):
                    x,y=[(np.frombuffer(src.read(frame),dtype='uint8')+np.uint8(offset)).astype('uint16')
                         for _ in range(2)]
                    for plane in (x,y):
                        dest.write(plane.astype('uint8').tobytes())
                    for k in (np.minimum(x,y),np.maximum(x,y)):
                        result=((k+(x+y+1)//2+1)//2).astype('uint8')
                        expected.append(hashlib.sha256(result.tobytes()).hexdigest())
    assert len(set(expected))==18
    sp.run(['ffmpeg','-v','error','-nostdin','-f','rawvideo','-s','3840x2160','-pix_fmt','gray',
            '-i',d/'planes.gray','-c:v','png','-compression_level','3','-pred','up',
            '-threads','1','-y',movie],check=True)
    return movie,expected


def check(d):
    movie,expected=generate(d)
    output=d/'result'
    for i in range(4):
        data=sp.check_output([binary('video',i),movie])
        hashes=[l.split(',')[-1].strip() for l in data.decode().splitlines() if not l.startswith('#')]
        assert hashes==expected
        if i==0:
            ref=data
        assert data==ref
    rng=random.Random(41319)
    runs={k:[] for k in labels}
    with open('work/unique.csv','w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['round','position','variant','wall_ms','cpu_ms','peak_kib'])
        for block in range(5):
            perm=list(range(4))
            rng.shuffle(perm)
            for row in range(4):
                for pos,k in enumerate([0,1,3,2]):
                    i=perm[(row+k)%4]
                    with output.open('wb') as dest:
                        t=probe([binary('video',i),movie],'unique',dest)
                    assert output.read_bytes()==ref
                    runs[labels[i]].append(t['wall_ms'])
                    writer.writerow([block*4+row,pos,labels[i],t['wall_ms'],t['cpu_ms'],t['kib']])
    print('PASS 18 distinct 4K output hashes, 80 launches. Clip SHA256',digest(movie))
    print('Median elapsed ms', {k:round(stats.median(v),2) for k,v in runs.items()})


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Python assertions required')
    with tempfile.TemporaryDirectory(dir='work') as folder:
        check(P(folder))
