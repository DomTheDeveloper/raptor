from pathlib import Path as P
import os,tempfile,subprocess as sp,ctypes as c
from concurrent.futures import ThreadPoolExecutor
s=P('labs/stream.rap').read_text()
f=P('labs/fold.rap').read_text()
with tempfile.TemporaryDirectory(dir='work') as tmp:
    d=P(tmp).resolve()
    env=dict(os.environ,RAPTOR_KERNEL_CACHE=str(d/'cache'))
    def check(text,status,name='case'):
        path=d/(name+'.rap');out=d/(name+'.o')
        path.write_text(text);out.write_bytes(b'intact')
        r=sp.run(['raptor/raptorc',str(path),'--kernel',str(out)],capture_output=True,env=env,timeout=90)
        if status:
            assert r.returncode==0 and r.stderr.startswith(status.encode()),r.stderr[:250]
            return out
        assert r.returncode!=0 and out.read_bytes()==b'intact',r.stderr[:250]
        return r.stderr.decode()[:105].strip()
    for src,k in ((s,'stream'),(f,'fold')):
        ref=P('work/'+k+'.o').read_bytes()
        assert check(src,'checked').read_bytes()==ref==check(src,'cached').read_bytes()
    print('PASS cache hits match uncached ELF')
    for (label,bad) in [
        ('shifted input',s.replace('a[i]','a[i+1]')),
        ('different domain',s.replace('j in range(n)','j in range(n-1)')),
        ('read before producer',s.replace('midpoint(a[i],b[i])','midpoint(lo[i],b[i])')),
        ('use of a different induction variable',s.replace('mid[j]','mid[i]')),
        ('duplicate write',s.replace('hi[j] =','lo[j] =')),
        ('early observable write',s.replace('mid[i] =','a[i] =')),
        ('invalid store range',s.replace('midpoint(a[i],b[i])','a[i]+1')),
        ('out of bounds helper',s.replace('midpoint(a[i],b[i])','midpoint(a[i]+1,b[i])')),
        ('invalid denominator',s.replace('(x+y+1)/2','(x+y+1)/0')),
        ('changed reduction sign',f.replace('hi[k] - lo[k]','lo[k] - hi[k]')),
        ('unproven sign',f.replace('hi[k] - lo[k]','a[k] - b[k]')),
        ('nonzero initializer',f.replace('score = 0','score = 1')),
        ('observable scratch',f.replace('var mid:','var a:')),
        ('tail effect',f.replace('    return score','    a[0] = 1\n    return score')),
        ('malformed input',s.replace('return 0','return ('))
    ]:
        print('PASS rejected',label,check(bad,None))
    assert len(list((d/'cache').iterdir()))==2
    for x in (d/'cache').iterdir():x.write_bytes(b'invalid')
    assert check(s,'checked').read_bytes()==P('work/stream.o').read_bytes()
    print('PASS corrupted cache recovered')
    def race(i):
        src=d/(str(i)+'.rap');src.write_text(f+'\n# parallel\n')
        dest=d/(str(i)+'.o')
        sp.run(['raptor/raptorc',str(src),'--kernel',str(dest)],capture_output=True,env=env,timeout=90,check=True)
        return dest.read_bytes()
    with ThreadPoolExecutor(max_workers=3) as pool:
        assert all(r==P('work/fold.o').read_bytes() for r in pool.map(race,range(6)))
    print('PASS concurrent cache publication')
    n=65536;T=c.c_ubyte*n
    for i,(src,expr) in enumerate([
        (s.replace('a[k] = hi[k]','a[k] = lo[k]').replace('b[k] = lo[k]','b[k] = hi[k]'),
            lambda x,y:((3*min(x,y)+max(x,y)+3)//4,(min(x,y)+3*max(x,y)+3)//4)),
        (s.replace('b[k] = lo[k]','b[k] = a[k]'),
            lambda x,y:((min(x,y)+3*max(x,y)+3)//4,)*2),
        (s.replace('a[k] = hi[k]','a[k] = mid[k]').replace('b[k] = lo[k]','b[k] = max(a[k],b[k])'),
            lambda x,y:((x+y+1)//2,max((x+y+1)//2,y))),
        (s.replace('a[k] = hi[k]','a[k] = (a[k]+b[k])%256').replace('b[k] = lo[k]','b[k] = mid[k]'),
            lambda x,y:((x+y)%256,(x+y+1)//2)),
        (s.replace('    for k in range(n):','    for t in range(n):\n        extra[t] = min(lo[t],hi[t])\n    for k in range(n):').replace('    var mid:', '    var extra: u8[=262144] = 0\n    var mid:').replace('b[k] = lo[k]','b[k] = extra[k]'),
            lambda x,y:((min(x,y)+3*max(x,y)+3)//4,(3*min(x,y)+max(x,y)+3)//4))
    ]):
        obj=check(src,'checked')
        so=d/('test%d.so'%i)
        sp.run(['gcc','-shared',str(obj),'-o',str(so)],check=True)
        run=c.CDLL(str(so)).raptor_inplace
        run.argtypes=[c.POINTER(c.c_ubyte)]*2+[c.c_long];run.restype=c.c_long
        a=T(*(j//256 for j in range(n)));b=T(*(j%256 for j in range(n)))
        assert run(a,b,n)==0
        assert all(expr(j//256,j%256)==(a[j],b[j]) for j in range(n))
        print('PASS alternate pipeline',i,n)
