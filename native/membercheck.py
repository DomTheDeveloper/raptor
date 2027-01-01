from common import *
import gzip,zlib,tempfile
root=os.getenv('EXTRA_TREE','raptor')
with tempfile.TemporaryDirectory(dir='work') as tmp:
    d=P(tmp).resolve()
    for n,reverse in [(1,1),(127,0),(65537,1),(262144,0)]:
        text=P('programs/members.rap').read_text().replace('inflate gzip 262144','inflate gzip '+str(n))
        if not reverse:text=text.replace('planes 1 0','planes 0 1')
        src=d/'test.rap';src.write_text(text)
        p=d/'test';sp.run([root+'/raptorc',src,'--pipeline',p],check=True)
        rng=random.Random(n);x=rng.randbytes(n);y=rng.randbytes(n)
        answers=bytearray(n*2)
        for i,(a,b) in enumerate(zip(x,y)):
            l,h=min(a,b),max(a,b)
            answers[reverse*n+i]=(3*h+l+3)//4
            answers[(1-reverse)*n+i]=(h+3*l+3)//4
        inp=d/'in.gz'
        inp.write_bytes(gzip.compress(x)+gzip.compress(y+x)+gzip.compress(y))
        raw=sp.check_output([p,inp],timeout=120)
        assert gzip.decompress(raw)==bytes(answers)*2
        for _ in range(2):
            z=zlib.decompressobj(31)
            assert z.decompress(raw)==bytes(answers) and z.eof
            raw=z.unused_data
        assert not raw
        for data in [b'bad',gzip.compress(x),gzip.compress(x+y)[:-1],gzip.compress(x+y)+b'!']:
            inp.write_bytes(data)
            assert sp.run([p,inp],stdout=sp.DEVNULL,stderr=sp.PIPE,timeout=120).returncode==3
        print('PASS gzip members',n,reverse,flush=True)
