from common import *
from validation import run
import shutil,tempfile,zlib,gzip,sqlite3
import numpy as np

def decoded(raw):
    d=zlib.decompressobj(31)
    b=d.decompress(raw)+d.flush()
    assert d.eof and not d.unused_data
    return b

def same(app,path):
    names=[exe(app,'native'),exe(app,'hand')]
    old=exe('gzip' if app=='fastgzip' else app,'before')
    f=decoded if app=='fastgzip' else lambda b:b
    ref=f(run([old,path]))
    for name in names:
        assert f(run([name,path]))==ref
    assert f(run([names[0],path],env=dict(os.environ,RAPTOR_SMALL='1')))==ref

with tempfile.TemporaryDirectory(dir='work') as tmp:
    d=P(tmp).resolve()
    for a in allapps:
        out=d/'full'
        run(build_cmd(a,'native',out),env=dict(os.environ,RAPTOR_FULL_LINK='1'))
        for dataset in ('base','fresh'):
            path=inputfile(a,dataset)
            assert run([out,path])==run([exe(a,'native'),path])
            same(a,path)
        print('PASS full link, prepared image, small mode and C',a,flush=True)
    # Only mutate a private COPY of the installed compiler for negative tests.
    tree=d/'isolated';shutil.copytree('raptor',tree,symlinks=True)
    image=tree/'verified/io/gzword.rti'
    orig=image.read_bytes()
    out=d/'probe'
    args=[tree/'raptorc','programs/gzip.rap','--pipeline',out]
    out.write_bytes(b'keep')
    for b in (orig[:8],orig[:96]+bytes([orig[96]^1])+orig[97:],(tree/'verified/io/av.rti').read_bytes()):
        image.write_bytes(b);run(args,False)
        assert out.read_bytes()==b'keep'
    image.unlink();run(args)
    assert run([out,'work/input.gz'])==run(['bin/gzip-native','work/input.gz'])
    print('PASS damaged, truncated and wrong runtime images, preserved destination and missing image fallback',flush=True)
    gz=d/'example.gz'
    rng=random.Random(3383)
    for bad in [b'',b'garbage',gzip.compress(b'x'*524288)[:-1],gzip.compress(b'x'*524288)+b'x',gzip.compress(b'x'*524289)]:
        gz.write_bytes(bad)
        run(['bin/fastgzip-native',gz],False)
    for raw in [gzip.compress(b'a'*262144)+gzip.compress(b'b'*262144),
                gzip.compress(rng.randbytes(524288)),gzip.compress(b'a'*524288),
                gzip.compress(b'a'*(34*524288))]:
        gz.write_bytes(raw);same('fastgzip',gz)
    for n in [1,129,65539,262144]:
        x=np.arange(n,dtype=np.uint32)%255
        y=(x*41+13)%256
        m=(x+y+1)//2
        l=((m+np.minimum(x,y)+1)//2).astype('uint8').tobytes()
        h=((m+np.maximum(x,y)+1)//2).astype('uint8').tobytes()
        gz.write_bytes(gzip.compress(x.astype('uint8').tobytes()+y.astype('uint8').tobytes()))
        for a in ['gzip','fastgzip']:
            for rev in [0,1]:
                source=P('programs/'+a+'.rap').read_text().replace('gzip 262144','gzip '+str(n))
                if not rev:source=source.replace('planes 1 0','planes 0 1')
                (d/'t.rap').write_text(source)
                run(['raptor/raptorc',d/'t.rap','--pipeline',out])
                assert decoded(run([out,gz]))==(l+h if rev else h+l)
    print('PASS both gzip orders and encoders, 16 combinations including tails, fallback and invalid archives',flush=True)
    sql=d/'wal.db'
    cx=sqlite3.connect(sql)
    assert cx.execute('pragma journal_mode=wal').fetchone()[0]=='wal'
    cx.execute('CREATE TABLE tiles(batch int,a BLOB,b BLOB)')
    cx.executemany('insert into tiles values(?,?,?)',[(i%16,rng.randbytes(8193),rng.randbytes(8193)) for i in range(397)])
    cx.commit();same('sqlite',sql);cx.execute('PRAGMA wal_checkpoint(TRUNCATE)').fetchall();same('sqlite',sql)
    cx.execute('update tiles set a=b');cx.commit();same('sqlite',sql);cx.close()
    print('PASS SQLite WAL and newly committed updates',flush=True)
    clip=d/'mixed.mkv'
    for pred in ['none','up','sub','mixed','paeth']:
        run(['ffmpeg','-v','error','-nostdin','-threads','1','-filter_threads','1','-f','rawvideo','-s','3840x2160','-pix_fmt','gray','-i','work/fresh.gray','-frames:v','2','-c:v','png','-pred',pred,'-threads','1','-y',clip])
        same('video',clip)
        print('PASS video prediction',pred,flush=True)
    print('PASS all comparisons')
