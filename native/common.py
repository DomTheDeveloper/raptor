from pathlib import Path as P
import hashlib,json,os,subprocess as sp,random,shlex,sys,itertools,statistics as stats
R=P('results')
apps=['sqlite','video','gzip'];vs=['before','native','hand']
adapters=['sql','av','gz']
io='raptor/verified/io/'
def digest(path):return hashlib.sha256(P(path).read_bytes()).hexdigest()
def pin(cpu):os.sched_setaffinity(0,{int(os.environ.get("CPU",cpu))})
def probe(cmd,tag,output=sp.DEVNULL):
    path=P('work/stat-'+tag)
    e=dict(os.environ);e.pop('RAPTOR_KERNEL_CACHE',None)
    p=sp.run(['bin/probe',str(path),*cmd],stdout=output,stderr=sp.PIPE,env=e,timeout=120)
    if p.returncode:raise RuntimeError((cmd,p.returncode,p.stderr[:512]))
    w,k,u,s=map(int,path.read_text().split())
    return dict(wall_ms=w/1e6,kib=k,cpu_ms=(u+s)/1000)
def exe(a,v):return 'bin/'+a+'-'+v
allapps=apps+['fastgzip']
kinds=['before','oldc','native','hand']
def variants(a):return kinds
def inputfile(a,which):
    i=min(2,allapps.index(a))
    return 'work/'+(['tiles.db','test.mkv','input.gz'] if which=='base' else ['fresh.db','fresh.mkv','fresh.gz'])[i]
def build_cmd(a,v,dest):
    i=allapps.index(a)
    old=v in ('before','oldc')
    tree='before' if old else 'raptor'
    if v in ('native','before'):
        return [tree+'/raptorc','programs/'+a+'.rap','--pipeline',dest]
    di=tree+'/verified/io/'
    ext=[[di+'sqlite3.o','-lm','-ldl','-pthread'],['-l:libavformat.so.61','-l:libavcodec.so.61','-l:libavutil.so.59','-lcrypto'],['-lz'],['-lz']][i]
    if i in [1,3]:ext+=['-l:libdeflate.so.0']
    if i==1:ext+=['-Wl,--allow-shlib-undefined']
    return ['gcc','-pthread','-O3','-march=native','-fPIC','-fwrapv','-ffunction-sections','-fdata-sections',*(['-DPAIR128'] if not old and i else []),'-DAPP='+str([1,2,3,5][i]),'labs/manual.c',di+('gzword' if a=='gzip' and not old else (adapters+['fastgz'])[i])+'.o','-Wl,--gc-sections',*ext,'-s','-Wl,--build-id=none'+('' if old else ',--rosegment,-z,nosectionheader,-z,pack-relative-relocs'),'-o',dest]
