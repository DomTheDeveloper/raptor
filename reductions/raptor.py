#!/usr/bin/env python3
"""Raptor reductions. Verify each proposed specialization before emitting native code."""
import argparse,hashlib,json,sys,os,re,tempfile,shutil,subprocess as sp,time
from pathlib import Path
sys.dont_write_bytecode=True
import rows,native,series,wordseries
from frontend import bare
HERE=Path(__file__).resolve().parent
def digest(b):return hashlib.sha256(b).hexdigest()
def canon(obj):return (json.dumps(obj,sort_keys=True,indent=2)+'\n').encode()
def require(x,why):
    if not x:raise ValueError(why)

SERIES_DRIVER=r'''
#include <iostream>
#include <string>
#include <new>
int main(int argc,char** argv){
    if(argc!=2){std::cerr<<"ArgumentError\n";return 2;}
    try{
        std::string s(argv[1]);
        size_t j=!s.empty() && (s[0]=='-'||s[0]=='+');
        if(j==s.size()||s.find_first_not_of("0123456789",j)!=std::string::npos){
            std::cerr<<"NumberFormatError\n";return 2;}
        mpz_class n(s[0]=='+'?s.substr(1):s,10);
        std::cout<<closed_auto(n)<<"\n"<<std::flush;return std::cout?0:3;
    }catch(const std::bad_alloc&){std::cerr<<"AllocationError\n";return 2;}
    catch(const std::exception&){std::cerr<<"RuntimeError\n";return 2;}
}'''

def translate(data):
    try:source=data.decode('ascii')
    except UnicodeError:raise ValueError('ParseError — ASCII source required.')
    files={'source.rap':data}
    kinds=re.findall(r'^def +\w+\s*\(\s*\w+\s*:\s*(\w+)',bare(source),re.M)
    if kinds==['int']:
        a=wordseries.enhance(series.plan(bare(source)));lean=a.pop('lean')
        files['main.cpp']=('#include <gmpxx.h>\n'+a.pop('cpp')+SERIES_DRIVER+'\n').encode()
        a.update(kind='series',loops_after=0,arrays_after=0,
                 work='Fixed number of bigint operations per compiled polynomial. Bit cost depends on input.')
    else:
        v=rows.program(source);lean=rows.proof(v)
        kernel,main,a=native.emit(v)
        a.update(name=v['name'],kind='rows',balanced=v.get('balanced',False))
        files['kernel.cpp']=kernel.encode()
        files['main.cpp']=main.encode()+(HERE/'driver.inc').read_bytes()+b'\n'
    name=a['name']
    require(re.fullmatch(r'[A-Za-z][A-Za-z_0-9]*',name),'NameError — Expected an ASCII function name starting with a letter.')
    # The proof, plan and native sources are regenerated together on verification.
    # Names in the mathematical model are compiler-generated, never user code.
    a.update(source_sha256=digest(data),proof_sha256=digest(lean.encode()),
             core_sha256=digest((HERE/'Kernel.lean').read_bytes()),
             generated_sha256={k:digest(b) for k,b in files.items() if k.endswith('.cpp')})
    files['Proof.lean']=lean.encode();files['plan.json']=canon(a)
    return name,files

def run(args,cwd):
    e=os.environ.copy()
    e['LEAN_PATH']=str(cwd)
    p=sp.run(args,cwd=cwd,env=e,capture_output=True,text=True)
    if p.returncode:raise ValueError('VerificationError — '+str(args[0])+' failed\n'+(p.stdout+p.stderr)[:4000])
    return p.stdout+p.stderr

def check_theorems(folder,entries):
    # One batch context amortizes Lean startup. Keep each theorem in its own namespace.
    src=['import Kernel']
    for j,(name,files) in enumerate(entries):
        lean=files['Proof.lean'].decode()
        require(lean.startswith(('import Std\n','import Kernel\n')) and not re.search(
            r'\b(sorry|admit|axiom|unsafe|native_decide)\b',lean),'ProofError — disallowed construct.')
        src.extend([f'namespace Plan{j}',lean.split('\n',1)[1],f'end Plan{j}'])
    (folder/'Batch.lean').write_text('\n'.join(src)+'\n')
    (folder/'Kernel.lean').write_bytes((HERE/'Kernel.lean').read_bytes())
    args=['lean','-j1','-DElab.async=false','--trust=0','-DwarningAsError=true']
    run(args+['-o','Kernel.olean','Kernel.lean'],folder)
    log=run(args+['Batch.lean'],folder)
    allowed={'propext','Quot.sound','Classical.choice'}
    for line in log.splitlines():
        m=re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
        require(m and (not m[1] or set(m[1].split(', '))<=allowed),'ProofError — unexpected declaration '+line)
    for j,(name,files) in enumerate(entries):
        expected=re.findall(r'^#print axioms (\w+)$',files['Proof.lean'].decode(),re.M)
        require('optimized' in expected and all(f"'Plan{j}.{k}' " in log for k in expected),
                'ProofError — missing checked theorem for '+name)
    (folder/'proof.log').write_text(log)
    return log

def build(entries,out,proof_only=False,rust=False):
    require(not out.exists(),'OutputError — choose a new output directory.')
    out.parent.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        d=Path(tmp)
        t0=time.monotonic_ns()
        log=check_theorems(d,entries)
        t1=time.monotonic_ns()
        (d/'Kernel.olean').unlink()
        flags=['g++','-std=c++17','-O3','-march=native','-mprefer-vector-width=512','-Wall','-Wextra','-Werror','-fno-lto']
        rust_flags=['rustc','--edition','2021','--crate-type','lib','--emit=obj','-C','opt-level=3','-C','panic=abort','-C','target-cpu=native','-C','codegen-units=1','-D','warnings']
        for name,files in entries:
            p=d/name;p.mkdir()
            for f,b in files.items():(p/f).write_bytes(b)
            if proof_only:continue
            if 'kernel.cpp' in files:run(flags+['-c','kernel.cpp','-o','kernel.o'],p)
            run(flags+['main.cpp','-lgmpxx','-lgmp','-o','run'],p)
            if rust and name=='Shared':
                require('kernel.rs' in files, 'BackendError — this combined program requires GMP only.')
                run(rust_flags+['kernel.rs','-o','llvm.o'],p)
                run(flags+['-DRAPTOR_RUST','main.cpp','llvm.o','-lgmpxx','-lgmp','-o','run-llvm'],p)
        t2=time.monotonic_ns()
        members={str(p.relative_to(d)):digest(p.read_bytes()) for p in sorted(d.rglob('*')) if p.is_file()}
        manifest=dict(files=members,functions=[name for name,_ in entries],proof_only=proof_only,
            lean=run(['lean','--version'],d).strip(),proof_ns=t1-t0,native_ns=t2-t1,
            checked_declarations=len(log.splitlines()),native_flags=flags,rust_flags=rust_flags if rust else None)
        (d/'manifest.json').write_bytes(canon(manifest))
        d.rename(out)
    return manifest

def prepare(sources,bundle=False):
    entries=[translate(p.read_bytes()) for p in sources]
    require(len(set(k for k,_ in entries))==len(entries),'BindingError — duplicate function.')
    if not bundle:return entries
    import shared,rust_backend
    require(all(name!='Shared' for name,_ in entries),'BindingError — Shared is reserved for the combined program.')
    vs=[rows.program(files['source.rap'].decode()) for name,files in entries if 'kernel.cpp' in files]
    require(len(vs)>=2 and all('kernel.cpp' in f for _,f in entries[:len(vs)]),
            'BindingError — list at least two row programs before any series.')
    basis,coefs=shared.derive(vs)
    kernel,main,plan=shared.emit(vs,basis,coefs)
    lean=shared.proof(vs,basis,coefs)
    files={'Proof.lean':lean.encode(),'kernel.cpp':kernel.encode(),'main.cpp':main.encode()}
    rust=rust_backend.emit(vs,basis)
    if rust is not None:files['kernel.rs']=rust.encode()
    plan.update(source_sha256=[digest(f['source.rap']) for _,f in entries[:len(vs)]],
                proof_sha256=digest(files['Proof.lean']),generated_sha256={k:digest(b) for k,b in files.items() if k.endswith(('.cpp','.rs'))})
    files['plan.json']=canon(plan)
    entries.append(('Shared',files))
    return entries

def verify(folder,sources,bundle=False):
    manifest=json.loads((folder/'manifest.json').read_text())
    entries=prepare(sources,bundle)
    require(manifest['functions']==[n for n,_ in entries],'BindingError — source function list changed.')
    for name,files in entries:
        for f,b in files.items():
            require((folder/name/f).read_bytes()==b,'BindingError — regenerated artifact differs at '+name+'/'+f)
    actual={str(p.relative_to(folder)):digest(p.read_bytes()) for p in sorted(folder.rglob('*'))
        if p.is_file() and p!=folder/'manifest.json'}
    require(manifest['files']==actual,'BindingError — archive digest mismatch.')
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);check_theorems(d,entries)
        for f in ['Kernel.lean','Batch.lean','proof.log']:
            require((d/f).read_bytes()==(folder/f).read_bytes(),'BindingError — proof batch differs.')
    print('PASS regenerated sources, native source text, manifests and Lean replay.')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('sources',type=Path,nargs='+')
    modes=p.add_mutually_exclusive_group(required=True)
    modes.add_argument('--build',type=Path)
    modes.add_argument('--prove',type=Path)
    modes.add_argument('--verify',type=Path)
    p.add_argument('--bundle',action='store_true',help='also reconstruct all row outputs from a shared input scan')
    p.add_argument('--rust',action='store_true',help='also build the combined kernel through rustc and LLVM')
    args=p.parse_args()
    require(not args.rust or args.bundle and args.build,'BackendError — --rust requires --bundle --build.')
    if args.verify:return verify(args.verify.resolve(),args.sources,args.bundle)
    entries=prepare(args.sources,args.bundle)
    manifest=build(entries,(args.build or args.prove).resolve(),bool(args.prove),args.rust)
    for name,files in entries:
        m=json.loads(files['plan.json'])
        print('PASS',name, m.get('row_formula',m.get('formula',m.get('features'))))
    print('Checked',manifest['checked_declarations'],'declarations in',round(manifest['proof_ns']/1e9,3),'s')
if __name__=='__main__':
    try:main()
    except (OSError,ValueError,KeyError,RecursionError) as exc:
        print(str(exc),file=sys.stderr);sys.exit(2)
