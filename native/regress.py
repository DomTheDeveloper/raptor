from pathlib import Path as P
import ctypes as c,os,subprocess as sp,tempfile,hashlib
def run():
 src=P('labs/bounded.rap').read_text()
 with tempfile.TemporaryDirectory(dir='work') as tmp:
    root=P(tmp).resolve()
    cache=root/'cache'
    env=dict(os.environ,RAPTOR_KERNEL_CACHE=str(cache))
    path=root/'test.rap'
    obj=root/'a.o'
    def check(text,status):
        path.write_text(text)
        obj.write_bytes(b'untouched')
        r=sp.run(['raptor/raptorc',str(path),'--kernel',str(obj)],capture_output=True,env=env,timeout=90)
        assert (r.returncode==0)==bool(status),r.stderr[:500]
        if status:assert r.stderr.startswith(status.encode()),r.stderr[:400]
        else:assert obj.read_bytes()==b'untouched'
        return obj.read_bytes()
    cold=check(src,'checked')
    assert cold==check(src,'cached')==P('work/before.o').read_bytes()
    f,=cache.iterdir()
    f.write_bytes(f.read_bytes()[:-5])
    assert check(src,'checked')==cold
    print('PASS private cache miss, hit, corruption recovery')
    cache.chmod(0o755);check(src,None);cache.chmod(0o700)
    for k,s in {
        'invalid syntax':src+'def invalid( \n',
        'unsupported result':src.replace('low(x,y)','(x*y)/255'),
        'index':src.replace('lo[i]','lo[i+1]'),
        'divide':src.replace('(x+y+1)/2','(x+y+1)/0'),
        'helper overflow':src.replace('low(x,y)','low(x+1,y)'),
        'invalid return':src.replace('return (x+y+1)/2','return x+y'),
        'repeated output':src.replace('hi[i]','lo[i]'),
        'unexpected bound':src.replace('[1..262144]','[0..262144]'),
    }.items():
        check(s,None)
        print('PASS rejected',k)
    assert len(list(cache.iterdir()))==1
    n=65536
    a=(c.c_ubyte*n)(*(i//256 for i in range(n)))
    b=(c.c_ubyte*n)(*(i%256 for i in range(n)))
    for j,(left,right,fn) in enumerate([
        ('x','y',lambda x,y:(x,y)),
        ('max(x,y)','min(y,x)',lambda x,y:(max(x,y),min(x,y))),
        ('midpoint(y,x)','midpoint(x,y)',lambda x,y:((x+y+1)//2,)*2),
        ('max(x-y,0)','min(x+y,255)',lambda x,y:(max(x-y,0),min(x+y,255))),
        ('(x+y)%256','(x-y+256)%256',lambda x,y:((x+y)%256,(x-y)%256)),
        ('high(y,x)','low(y,x)',lambda x,y:((min(x,y)+3*max(x,y)+3)//4,(3*min(x,y)+max(x,y)+3)//4))
    ]):
        text=src.replace('= low(x,y)','= '+left).replace('= high(x,y)','= '+right)
        assert check(text,'checked')!=cold
        so=root/(str(j)+'.so')
        sp.run(['gcc','-shared',str(obj),'-o',str(so)],check=True)
        kernel=c.CDLL(str(so)).raptor_kernel
        kernel.argtypes=[c.POINTER(c.c_ubyte)]*4+[c.c_long]
        kernel.restype=c.c_long
        l,h=(c.c_ubyte*n)(),(c.c_ubyte*n)()
        assert kernel(a,b,l,h,n)==0
        assert all(fn(x,y)==(u,v) for x,y,u,v in zip(a,b,l,h))
        print('PASS changed source and 65536 results',left,right)
    assert len(list(cache.iterdir()))==7
if __name__=='__main__':run()
