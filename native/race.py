from common import *
import zlib
from statistics import median
pin(3)
for k in ['RAPTOR_SMALL','RAPTOR_FULL_LINK','RAPTOR_AV_LINK','RAPTOR_KERNEL_CACHE']:os.environ.pop(k,None)
def verify(a,which,path):
    raw=path.read_bytes()
    ref=R/(('fresh-' if which=='fresh' else '')+['sql','ffmpeg','gzip','gzip'][allapps.index(a)]+'.expect')
    if a=='sqlite':assert raw==ref.read_bytes()
    elif a=='video':
        hashes=[line.split(',')[-1].strip() for line in raw.decode().splitlines() if not line.startswith('#')]
        assert hashes==json.loads(ref.read_text())
    else:
        d=zlib.decompressobj(31)
        assert hashlib.sha256(d.decompress(raw)+d.flush()).hexdigest()==ref.read_text().strip()
        assert d.eof and not d.unused_data
    return dict(sha=hashlib.sha256(raw).hexdigest(),out_bytes=len(raw))
def run(phase):
    rng=random.Random(7836 if phase=='build' else 3764)
    only=os.getenv('ONLY')
    results=[] if not only else [r for r in json.loads((R/(phase+'.json')).read_text()) if r['app']!=only]
    refs={}
    for b in range(4):
        jobs=[(a,w) for a in allapps for w in (['base','fresh'] if phase=='run' else ['build'])]
        rng.shuffle(jobs)
        for a,w in jobs:
            vs=variants(a).copy()
            rng.shuffle(vs)
            orders=[[vs[(i+j)%4] for j in (0,1,3,2)] for i in range(4)] if len(vs)==4 else [vs,vs[::-1]]*2
            rng.shuffle(orders)
            if only and a!=only:continue
            for j,seq in enumerate(([vs] if b==0 else [])+orders, -1 if b==0 else 0):
                for pos,v in enumerate(seq):
                    row=dict(app=a,dataset=w,phase=phase,version=v,batch=b+1,trial=b*4+j,position=pos)
                    name=exe(a,v)
                    if phase=='build':
                        dest='work/build-out'
                        P(dest).unlink(missing_ok=True)
                        t=probe(build_cmd(a,v,dest),'time')
                        if j==-1:P(dest).replace(name)
                        else:assert digest(dest)==digest(name)
                        t.update(sha=digest(name),out_bytes=P(name).stat().st_size)
                    else:
                        path=P('work/test-output')
                        with path.open('wb') as f:t=probe([name,inputfile(a,w)],'time',f)
                        t.update(verify(a,w,path))
                        assert refs.setdefault((a,w),t['sha'])==t['sha'],(a,w,v)
                    if j>=0:results.append({**row,**t})
            print(phase,b+1,a,w,[(v,round(median(r['wall_ms'] for r in results if r['app']==a and r['dataset']==w and r['batch']==b+1 and r['version']==v),2)) for v in variants(a)],flush=True)
            (R/(phase+'.json')).write_text(json.dumps(results,indent=1))
if __name__=='__main__':
    print(os.sched_getaffinity(0),flush=True)
    run("run")
