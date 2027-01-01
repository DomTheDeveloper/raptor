"""raptorc session: one JSON request per line on stdin, with a private LRU.
A miss calls the installed validating frontend on a byte-for-byte snapshot.
Only compiler-produced output can enter the cache. No disk proofs are trusted.
A build always links a fresh executable, including on a native-object hit.
The optional self-contained C adapter is trusted host code supplied explicitly.
"""
import collections,json,os,pathlib,re,shutil,subprocess as sp,sys,tempfile,time
P=pathlib.Path
here=P(__file__).resolve().parent
v=here.parent/'verified'
front=here/'validate'
def call(args,**kw):
    p=sp.run(args,stdout=sp.PIPE,stderr=sp.PIPE,**kw)
    if p.returncode:raise ValueError(p.stderr.decode('utf8','replace')[:2048] or 'tool failed')
    return p.stdout
def target():
    options=call(['gcc','-Q','-march=native','--help=target']).decode()
    return [o+re.search(r'^\s*'+re.escape(o)+r'\s+(\S+)',options,re.M)[1] for o in ('-march=','-mtune=')]
class LRU:
    def __init__(self):
        self.data=collections.OrderedDict()
        self.size=0
    def obtain(self,key,build):
        if key in self.data:
            self.data.move_to_end(key)
            return self.data[key],True
        val=build()
        weight=len(key)+len(val)
        if weight<=16<<20:
            while len(self.data)>=128 or self.size+weight>32<<20:
                k,b=self.data.popitem(last=False)
                self.size-=len(k)+len(b)
            self.data[key]=val
            self.size+=weight
        return val,False
proofs=LRU()
objects=LRU()
cc1=call(['gcc','-print-prog-name=cc1']).decode().strip()
arch=target()
def identity():
    return [(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns) for s in
            (f.stat() for f in (front,here/'validate.bin',v/'raptorc',P(cc1),P(shutil.which('as')),P(shutil.which('gcc'))))]
stamp=identity()
def snapshot(path,limit=16<<20):
    with P(path).open('rb') as f:b=f.read(limit+1)
    if len(b)>limit:raise ValueError('file size limit')
    return b
def request(q,d):
    if stamp!=identity():raise ValueError('compiler changed, start a fresh session')
    if set(q)-{'source','modules','output','adapter','define','library','action','recode'}:raise ValueError('unexpected field')
    action=q.get('action','build')
    if action not in ('build','emit'):raise ValueError('expected build or emit')
    def verified(src):
        def admit():
            (d/'unit.rap').write_bytes(src)
            return call([front,d/'unit.rap','--emit-c'])
        return proofs.obtain(src,admit)
    if 'modules' in q:
        modules=q['modules']
        if 'source' in q or not isinstance(modules,dict) or not 1<=len(modules)<=128:
            raise ValueError('expected one to 128 separate native modules')
        # Modules share no source bindings. Each has its own validation.
        # Only the ordinary integer ABI with an identical prologue is eligible.
        # Namespace the generated symbols with a length prefix to avoid clashes.
        prefix=None
        parts=[]
        phit=True
        size=0
        for name,path in modules.items():
            if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]{0,60}',name):raise ValueError('bad module name')
            unit,hit=verified(snapshot(path))
            size+=len(unit)
            if size>16<<20:raise ValueError('module output limit')
            phit=phit and hit
            h,sep,b=unit.partition(b'static inline long fn_')
            if (not sep or b'#' in b or b'"' in b or b"'" in b or
                b'int raptor_main(' not in b or (prefix is not None and h!=prefix)):
                raise ValueError('only independent ordinary integer modules can be bundled')
            prefix=h
            tag=('unit'+str(len(name))+'_'+name+'_').encode()
            parts.append(re.sub(rb'\b(?:fn_[a-zA-Z0-9_]+|raptor_main)\b',lambda m:tag+m[0],sep+b))
        code=prefix+b'\n'.join(parts)
    else:code,phit=verified(snapshot(q['source']))
    if action=='emit':
        (d/'emitted.c').write_bytes(code)
        return d/'emitted.c',phit,False
    library=q.get('library','')
    define=q.get('define','')
    if library and not re.fullmatch(r'[a-zA-Z0-9._+-]+',library):raise ValueError('invalid library')
    if define and not re.fullmatch(r'[a-zA-Z_][a-zA-Z0-9_]*',define):raise ValueError('invalid symbol')
    if 'adapter' in q:
        data=snapshot(q['adapter'])
        if b'#include' in data or b'\0' in data:raise ValueError('expected a self-contained C adapter')
        code=b'#define raptor_main unused_entry\n'+code+b'\n#undef raptor_main\n'
        if define:code+=b'#define '+define.encode()+b' 1\n'
        code+=data
    elif define or library:raise ValueError('adapter required')
    # Pin the exact runtime header supplied to cc1. No source file paths
    # or editable compiler receipts are used as proof keys.
    rt=snapshot(v/'rt.h')
    scalar=snapshot(v/'scalar.h') if b'#include "scalar.h"' in code else b''
    unit=d/'unit.c'
    obj=d/'unit.o'
    prog=d/'program'
    common=['-O3','-fwrapv','-ffunction-sections','-fdata-sections']
    def generate():
        unit.write_bytes(code)
        (d/'rt.h').write_bytes(rt)
        if scalar:(d/'scalar.h').write_bytes(scalar)
        if library:
            call(['gcc',*common,'-march=native','-c',unit,'-o',obj])
        else:
            assembly=d/'unit.s'
            call([cc1,'-quiet','-nostdinc',*common,*arch,'-ffp-contract=off','-fno-math-errno',
                  '-fPIE','-ffreestanding','-fno-builtin','-fno-stack-protector',
                  '-fno-asynchronous-unwind-tables','-fno-tree-loop-distribute-patterns',
                  '-Werror=implicit-function-declaration',unit,'-o',assembly])
            call(['as','--64',assembly,'-o',obj])
        return obj.read_bytes()
    key=bytes([bool(library)])+len(rt).to_bytes(8,'little')+rt+len(scalar).to_bytes(8,'little')+scalar+code
    if q.get('recode'):binary,ohit=generate(),False
    else:binary,ohit=objects.obtain(key,generate)
    obj.write_bytes(binary)
    if library:
        call(['gcc',obj,v/'rt.o','-Wl,--gc-sections','-l:'+library,'-o',prog])
    else:
        call(['ld','--gc-sections','-pie','--no-dynamic-linker','--defsym=raptor_pie=1',
              '-T',v/'flat.ld',v/'boot.o',obj,v/'rt.o','-o',prog])
    return prog,phit,ohit
for line in sys.stdin:
    try:
        start=time.monotonic_ns()
        q=json.loads(line)
        dest=P(q['output']).absolute()
        with tempfile.TemporaryDirectory(dir=dest.parent,prefix='.raptor-') as work:
            result,p,o=request(q,P(work))
            if identity()!=stamp:raise ValueError('compiler changed during build')
            os.replace(result,dest)
        answer=dict(ok=True,proof_hit=p,object_hit=o,ns=time.monotonic_ns()-start)
    except Exception as e:answer=dict(ok=False,error=str(e)[:2048])
    print(json.dumps(answer),flush=True)

