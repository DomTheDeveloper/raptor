from common import *
import gzip,sqlite3,tempfile
def run(args,good=True,**kw):
    r=sp.run(args,stdout=sp.PIPE,stderr=sp.PIPE,timeout=120,**kw)
    assert r.returncode==0 if good else r.returncode in [1,2,3],(args,r.returncode,r.stderr[:200])
    return r.stdout
def scalar(a,b):
    u,v=min(a,b),max(a,b)
    return ((3*v+u+3)//4,(v+3*u+3)//4)
def pair(a,b):
    return tuple(map(bytes,zip(*(scalar(x,y) for x,y in zip(a,b)))))
def check_all():
    with tempfile.TemporaryDirectory(dir='work') as tmp:
        d=P(tmp).resolve()
        def compile(src,good=True):
            path=d/'test.rap';target=d/'test'
            path.write_text(src)
            if not good:target.write_bytes(b'intact')
            run(['raptor/raptorc',path,'--pipeline',target],good)
            if not good:assert target.read_bytes()==b'intact'
            return target
        s,v,g=[P('programs/'+a+'.rap').read_text() for a in apps]
        for name,bad in [
            ('unknown identifier',s.replace('tiles','unused]')),
            ('foreign group',s.replace('sum_by_key 16','sum_by_key 70000')),
            ('invalid order',s.replace('descending','unordered')),
            ('no sum',s.replace('    sum_by_key 16\n','')),
            ('invalid target',s.replace('apply transform','apply midpoint')),
            ('fold on frames',s.split('pipeline:')[0]+'pipeline:'+v.split('pipeline:')[1]),
            ('stream on SQL',g.split('pipeline:')[0]+'pipeline:'+s.split('pipeline:')[1]),
            ('changed sign',s.replace('hi[k] - lo[k]','lo[k] - hi[k]')),
            ('unknown dimensions',v.replace('2160','0')),
            ('wrong sink',v.replace('framehash sha256','deflate gzip 1')),
            ('arbitrary command',v+'    shell arbitrary\n'),
            ('malformed input',v+'    \x00\n'),
            ('wrong input access',g.replace('a[i]','a[i+1]')),
            ('duplicate output',g.replace('1 0','0 0')),
            ('unmatched record',g.replace('    pairs\n','')),
            ('block size',g.replace('gzip 262144','gzip 262145')),
            ('deflate level',g.replace('deflate gzip 1','deflate gzip 10')),
            ('missing marker',g.replace('pipeline:','flow:'))
        ]:
            compile(bad,False);print('PASS rejected',name,flush=True)
        db=d/'t.db';cx=sqlite3.connect(db);cx.execute('CREATE TABLE t(k INTEGER,x BLOB,y BLOB)')
        q=s.replace('tiles batch a b','t k x y').replace('sum_by_key 16','sum_by_key 9').replace('descending','ascending')
        program=compile(q)
        assert run([program,db])==b''
        records=[(7,bytes([0,20]),bytes([255,20])),(0,b'a',b'a'),(4,b'x',b'x'),(7,b'b',b'b')]
        cx.executemany('insert into t values(?,?,?)',records);cx.commit()
        assert run([program,db])==b'0 1 0\n4 1 0\n7 2 128\n'
        for bad in [(-1,b'a',b'b'),(9,b'a',b'b'),(2,None,b'b'),(2,b'a',b'ab'),(3,b'',b''),(1,'x','y'),('q',b'a',b'a')]:
            cx.execute('insert into t values(?,?,?)',bad);cx.commit()
            run([program,db],False)
            cx.execute('delete from t where rowid=(select max(rowid) from t)');cx.commit()
        cx.close()
        print('PASS alternate SQL schema, sparse groups, ties, empty input and seven bad rows',flush=True)
        rng=random.Random(773)
        for size,rev in ((1,False),(63,True),(65,False),(65537,True),(131071,False)):
            x=rng.randbytes(size);y=rng.randbytes(size);h,l=pair(x,y)
            prog=compile(g.replace('gzip 262144','gzip '+str(size)).replace('planes 1 0','planes 1 0' if rev else 'planes 0 1').replace('deflate gzip 1','deflate gzip 5'))
            payload=gzip.compress(x+y,mtime=0)
            path=d/'sample.gz'
            for body in [payload*2,gzip.compress(x)+gzip.compress(y+x)+gzip.compress(y)]:
                path.write_bytes(body)
                assert gzip.decompress(run([prog,path]))==((l+h) if rev else (h+l))*2
            for bad in [payload[:-2],payload+b'junk',gzip.compress(x),b'raw',b'',gzip.compress(x+y+b'x'),payload[:-6]+bytes([payload[-6]^1])+payload[-5:]]:
                path.write_bytes(bad);run([prog,path],False)
            print('PASS gzip length',size,'two multi-member cases, seven failures',flush=True)
        w,h=127,63;n=w*h
        def video(k):
            frames=[rng.randbytes(n) for _ in range(k)]
            path=d/'t.mkv'
            run(['ffmpeg','-v','error','-threads','1','-filter_threads','1','-f','rawvideo','-s',str(w)+'x'+str(h),'-pix_fmt','gray','-i','-','-c:v','png','-threads','1','-y',path],input=b''.join(frames))
            return path,frames
        prog=compile(v.replace('3840 2160','127 63').replace('planes 1 0','planes 0 1'))
        path,frames=video(6)
        output=run([prog,path])
        hashes=[line.split(b',')[-1].strip().decode() for line in output.splitlines() if not line.startswith(b'#')]
        assert hashes==[hashlib.sha256(data).hexdigest() for i in range(0,6,2) for data in pair(frames[i],frames[i+1])]
        run(['bin/video-native',path],False)
        path,_=video(3);run([prog,path],False)
        path.write_bytes(b'invalid file');run([prog,path],False)
        print('PASS six padded-stride frames, reversed ordering, invalid dimensions, odd frames and invalid input')
        for a in apps:
            src=P('programs/'+a+'.rap').read_text()
            assert digest(compile(src))==digest(exe(a,'native'))
        print('PASS compiler determinism on all three programs')
if __name__=='__main__':check_all()
