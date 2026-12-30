"""Check block stores and tails for all eight output alignments."""
import ctypes as c
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[2]
U,I=c.c_uint32,c.c_int64
LIMIT=1000000
RNG=random.Random(56789)
PARAMS='(x: int[1..1000000], y: int[1..1000000]) -> int:\n'


def compile_examples(work,width):
    cases={}
    for k in (8,64,4096):
        cases['align'+str(k)]=(f'    return (y + {k-1}) / {k} * {k}\n',
                                  lambda x,y,k=k: ((y+k-1)//k)*k)
    for k in (256,65536):
        cases['sum'+str(k)]=(f'''    var u = y % {k}
    var v = x % {k}
    if u + v > {k-1}:
        return {k-1}
    return u + v
''', lambda x,y,k=k: min(y%k+x%k,k-1))
    cases['near']=('    return (x + 62) / 64 * 64\n',lambda x,y: ((x+62)//64)*64)
    files=[]
    for name,(body,_) in cases.items():
        path=work/(name+'.rap')
        path.write_text('halt def '+name+PARAMS+body)
        files.append(path)
    target=work/('out'+str(width))
    flags=[] if width is None else ['--vector-width',str(width)]
    subprocess.run([sys.executable,ROOT/'raptor','columns',*files,*flags,'-o',target],
                   stdout=subprocess.DEVNULL,check=True)
    code=(target/'columns.cpp').read_text()
    # The source contains separate GCC and Clang branches. Check each
    # eligible function and the near miss independently of the host compiler.
    for name in cases:
        body=code.split('extern "C" bool raptor_'+name+'(',1)[1].split('\n}',1)[0]
        count=0 if name=='near' else 1
        assert body.count('const auto store =')==2*count,name
        assert body.count('#pragma GCC unroll')==count,name
        assert body.count('#pragma clang loop unroll_count')==count,name
    return cases,c.CDLL(str(target/'columns.so'))


def test(work,width):
    cases,lib=compile_examples(work,width)
    RNG.seed(56789)
    calls=0
    for name,(_,ref) in cases.items():
        fn=getattr(lib,'raptor_'+name)
        fn.argtypes=[c.c_void_p]*3+[c.c_size_t]
        fn.restype=c.c_bool
        for n in [*range(131),160,192,224,768,1024,1056]:
            a,b=[(U*n)(*(RNG.randint(1,LIMIT) for _ in range(n))) for _ in range(2)]
            values=[ref(x,y) for x,y in zip(a,b)]
            dest=(I*(n+16))()
            for k in range(8):
                dest[:]=[-1]*(n+16)
                start=c.byref(dest,k*8)
                assert fn(a,b,start,n)
                assert list(dest)==[-1]*k+values+[-1]*(16-k)
                if n:
                    prev=b[-1]
                    b[-1]=0
                    dest[k]=-1
                    untouched=bytes(dest)
                    assert not fn(a,b,start,n) and bytes(dest)==untouched
                    b[-1]=prev
                calls+=1
    print('PASS',calls,'block and tail cases with sentinels',os.getenv('CXX','g++'),width or 'default')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    with tempfile.TemporaryDirectory() as tmp:
        for width in (None,256):
            test(Path(tmp),width)
