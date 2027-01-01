from pathlib import Path as P
import numpy as np,sqlite3,gzip,subprocess as sp,hashlib,json,os
os.sched_setaffinity(0,{int(os.getenv('FIXCPU','5'))})
d=P("work")
def ref(a,b):
 x=a.astype('uint16');y=b.astype('uint16')
 m=(x+y+1)//2
 return ((np.minimum(x,y)+m+1)//2).astype('uint8'),((np.maximum(x,y)+m+1)//2).astype('uint8')
rng=np.random.default_rng(7765)
db=d/'tiles.db'
db.unlink(missing_ok=True)
cx=sqlite3.connect(db);cx.execute('CREATE TABLE tiles(batch INTEGER,a BLOB,b BLOB)')
scores=[0]*16
for i in range(1024):
 a,b=rng.integers(0,256,(2,16384),dtype='uint8')
 cx.execute('INSERT INTO tiles VALUES(?,?,?)',(i%16,a.tobytes(),b.tobytes()))
 l,h=ref(a,b);scores[i%16]+=int((h-l).sum())
cx.commit();cx.close()
P('results/sql.expect').write_text(''.join('%d 64 %d\n'%(i,scores[i]) for i in sorted(range(16),key=lambda k:(-scores[k],k))))
print('SQLite',db.stat().st_size,flush=True)
H=hashlib.sha256()
with gzip.open(d/'input.gz','wb',compresslevel=1) as f:
 for j in range(16):
    x=np.arange(262144,dtype='uint32')
    a=((x*7+j*23+(x//103))%256).astype('uint8')
    b=((x//7+3*j+x//2048)%256).astype('uint8')
    f.write(a.tobytes()+b.tobytes());l,h=ref(a,b);H.update(l.tobytes()+h.tobytes())
P('results/gzip.expect').write_text(H.hexdigest())
print('gzip',flush=True)
# Four deterministic grayscale frames stored losslessly with PNG in Matroska.
n=3840*2160
with P('work/original.gray').open('wb') as dest:
 for t in range(4):
    x=np.arange(3840,dtype='int32')
    for y in range(2160):
        dest.write(((x//3+y//4+17*t+91*(((x+t*79)//113+y//53)%2))%256).astype('uint8'))
cmd=['ffmpeg','-nostdin','-hide_banner','-loglevel','error','-threads','1','-filter_threads','1','-f','rawvideo','-s','3840x2160','-pix_fmt','gray','-i','work/original.gray','-c:v','png','-compression_level','1','-threads','1','-y','work/test.mkv']
sp.run(cmd,check=True)
proc=sp.Popen(['ffmpeg','-nostdin','-hide_banner','-loglevel','error','-threads','1','-i','work/test.mkv','-pix_fmt','gray','-f','rawvideo','-threads','1','-'],stdout=sp.PIPE)
hashes=[];n=3840*2160
for i in range(2):
 a=np.frombuffer(proc.stdout.read(n),dtype='uint8');b=np.frombuffer(proc.stdout.read(n),dtype='uint8')
 assert len(a)==len(b)==n
 s=[hashlib.sha256(),hashlib.sha256()]
 for k in range(0,n,262144):
    l,h=ref(a[k:k+262144],b[k:k+262144]);s[0].update(l);s[1].update(h)
 hashes.extend(t.hexdigest() for t in s)
assert not proc.stdout.read() and not proc.wait()
P('results/ffmpeg.expect').write_text(json.dumps(hashes))
print('FFmpeg',hashes,flush=True)
