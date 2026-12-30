"""Source-directed x86-64 SysV lowering and matching registered FPGA circuit."""
import hashlib
import json
import platform
from pathlib import Path
import shutil
import subprocess
import tempfile

from .phase import plan_source
from .phase_rtl import render


def command(*args, cwd=None):
    p = subprocess.run(args, text=True, capture_output=True, cwd=cwd)
    if p.returncode:
        raise ValueError(p.stderr.strip() or 'machine tool failed')
    return p.stdout


def target():
    if platform.machine() not in ('x86_64','AMD64') or platform.system() != 'Linux':
        raise ValueError('native machine backend requires Linux x86-64')
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp)/'probe'
        command('gcc','-O2',Path(__file__).with_name('target.c'),'-o',probe)
        data = command(probe).splitlines()
    vendor,family,model,stepping,guest = data[0].split()
    caches = []
    for line in data[2:]:
        level,kind,block,total = map(int,line.split())
        caches.append(dict(level=level,kind={1:'data',2:'instruction',3:'unified'}.get(kind,'other'),
                           line_bytes=block,bytes=total))
    macros = command('gcc','-E','-dM','-march=native','-x','c','/dev/null')
    enabled = {row.split()[1] for row in macros.splitlines() if row.startswith('#define ')}
    tune = next((v[7:-2] for v in sorted(enabled) if v.startswith('__tune_') and v.endswith('__')), 'generic')
    features = [s for s in ('BMI','BMI2','AVX2','AVX512F','AVX512VL','AVX512VNNI','LZCNT')
                if '__'+s+'__' in enabled and (s!='BMI2' or int(data[1]))]
    return dict(cpu='native',vendor=vendor,family=int(family),model=int(model),
                stepping=int(stepping),guest=bool(int(guest)),compiler_tune=tune,
                features=features,caches=caches)


def assembly(spec, inputs, cpu):
    """Generate a leaf function and RIP-relative data in one relocation-free section."""
    k = spec['count']
    period, prefix = spec['period'],spec['prefix']
    rows = spec['coefficients']
    width = next(w for w in (16,32,64) if max(spec['signed_bits'])<=w)
    stride = spec['stride']
    nmax = int(inputs[k]['hi'])
    quantum = next((x['line_bytes'] for x in cpu.get('caches',[])
                    if x['level']==1 and x['kind']=='data'),64)
    align = quantum if quantum in (32,64,128) else 64
    ops = ['.intel_syntax noprefix','.text','.globl raptor_run','.type raptor_run,@function',
           f'.balign {align}','raptor_run:', '    test rdx, rdx', '    jz .Lbad']
    def ins(*xs):
        ops.extend('    '+x for x in xs)
    for name,dom in zip(('rdi','rsi'),inputs):
        lo,hi = int(dom['lo']),int(dom['hi'])
        for bound,cc in [(lo,'jb'),(hi,'ja')]:
            if bound==0 and cc=='jb':
                continue
            cmp=str(bound)
            if bound>=1<<31:
                ins(f'movabs rax, {bound}')
                cmp='rax'
            ins(f'cmp {name}, {cmp}',cc+' .Lbad')
    if k==1:
        ins('mov rax, rdi','mov rdi, rsi','mov rsi, rax')
    if spec['seed_base']:
        lo = spec['seed_base']
        if lo<1<<31:
            ins(f'sub rsi, {lo}')
        else:
            ins(f'movabs rax, {lo}','sub rsi, rax')

    # Keep the quotient in r8 and the residue in eax. The bound below
    # precludes a reciprocal rounding error anywhere in the input domain.
    needs = []
    if period & (period-1)==0:
        path = 'shift'
        ins('mov r8, rdi','mov eax, edi',f'and eax, {period-1}')
        if period>1:
            ins(f'shr r8, {period.bit_length()-1}')
    else:
        reciprocal = ((1<<64)+period-1)//period
        ins('mov r9, rdx')
        if nmax*(reciprocal*period-(1<<64)) < 1<<64:
            if 'BMI2' in cpu.get('features',[]):
                needs.append('BMI2')
                path = 'mulx'
                ins(f'movabs rcx, {reciprocal}','mov rdx, rdi','mulx r8, rax, rcx')
            else:
                path = 'mul'
                ins(f'movabs rax, {reciprocal}','mul rdi','mov r8, rdx')
            ins(f'imul ecx, r8d, {period}','mov eax, edi','sub eax, ecx')
        else:
            path = 'div'
            ins('mov rax, rdi','xor edx, edx',f'mov ecx, {period}','div rcx',
                'mov r8, rax','mov eax, edx')
        ins('mov rdx, r9')
    if prefix:
        ins(f'add eax, {prefix}',f'cmp rdi, {prefix}','cmovb eax, edi')
    if stride>1:
        ins(f'shl eax, {stride.bit_length()-1}')
    ins('add eax, esi','lea rcx, [rip + .Ldata]')
    if width==16:
        ins('mov eax, DWORD PTR [rcx+rax*4]','movsx r10, ax','sar eax, 16','cdqe')
    elif width==32:
        ins('mov rax, QWORD PTR [rcx+rax*8]','movsxd r10, eax','sar rax, 32')
    else:
        ins('shl eax, 4','mov r10, [rcx+rax]','mov rax, [rcx+rax+8]')
    ins('imul rax, r8','add rax, r10','mov [rdx], rax','mov eax, 1','ret')
    ops.append('.Lbad:')
    ins('xor eax, eax','ret')
    ops.extend(['.size raptor_run,.-raptor_run',f'.balign {align},0','.Ldata:'])
    directive={16:'.short',32:'.long',64:'.quad'}[width]
    for a,b in rows:
        ins(f'{directive} {a},{b}')
    ops.append('.section .note.GNU-stack,"",@progbits')
    return '\n'.join(ops)+'\n',dict(required=needs,quotient=path,alignment=align,
                                     element_bits=width,table_bytes=len(rows)*width//4)


def generate(source, destination, cpu='native'):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Choose a new machine output directory")
    if cpu not in ('native','x86-64'):
        raise ValueError('expected native or x86-64')
    profile = target() if cpu=='native' else {'cpu':cpu,'features':[]}
    with tempfile.TemporaryDirectory(prefix='raptor-machine-') as tmp:
        d = Path(tmp)
        plan,spec = plan_source(source,d)
        source_asm,params = assembly(spec,plan['inputs'],profile)
        (d/'machine.S').write_text(source_asm)
        (d/'phase.v').write_text(render(spec,plan['inputs']))
        (d/'table.json').write_text(json.dumps(spec,separators=(',',':'))+'\n')
        command('as','--64','machine.S','-o','machine.o',cwd=d)
        if 'R_X86_' in command('readelf','-Wr','machine.o',cwd=d):
            raise ValueError('unexpected unresolved relocation')
        command('ld','-shared','-z','noexecstack','-z','defs','--build-id=none',
                'machine.o','-o','machine.so',cwd=d)
        for obj,raw in [('machine.o','machine.bin'),('machine.so','linked.bin')]:
            command('objcopy','-O','binary','-j','.text',obj,raw,cwd=d)
        body = (d/'machine.bin').read_bytes()
        if body!=(d/'linked.bin').read_bytes():
            raise ValueError('linker changed the raw image')
        text = command('objdump','-Mintel','-d','--disassemble=raptor_run','machine.so',cwd=d)
        (d/'disassembly.txt').write_text(text)
        files = ('machine.bin','machine.S','machine.o','machine.so','table.json','phase.v','disassembly.txt')
        params.update(image_bytes=len(body),symbol='raptor_run',abi='SysV AMD64 bool (i64,i64,i64*)')
        summary = dict(version=1, entry=plan['entry'],source_sha256=plan['source_sha256'],
                       inputs=plan['inputs'],cpu=profile,code=params,
                       operators=[u['op'] for u in plan['units']],calls=len(plan['calls']),
                       fpga={'top':'raptor_phase','stages':3,'initiation_interval':1},
                       phase={k:v for k,v in spec.items() if k!='coefficients'},
                       sha256={f:hashlib.sha256((d/f).read_bytes()).hexdigest() for f in files})
        (d/'machine.json').write_text(json.dumps(summary,indent=2)+'\n')
        destination.mkdir(parents=True)
        try:
            for f in (*files,'machine.json'):
                shutil.copyfile(d/f,destination/f)
        except OSError:
            shutil.rmtree(destination)
            raise
        return summary


def fuse_checked(source, cpp):
    """Route both checked scalar entries through the same x86-64 leaf.

    Match compiler-owned signatures, never user identifiers. Unsupported
    frontends, missing word entries and declined certificates keep their
    original path. The enclosing exact fallback remains unchanged.
    """
    import re
    pattern = re.compile(
        r"^static inline bool raptor_run(?:_t)?_try\(int64_t (w[0-9]+), "
        r"int64_t (w[0-9]+), int64_t\* out\) \{$", re.M)
    first = pattern.search(cpp)
    if not first or "raptor_run_try_h0(" not in cpp or "raptor_joint_phase" in cpp:
        return cpp, None
    with tempfile.TemporaryDirectory(prefix='raptor-fuse-') as tmp:
        path = Path(tmp)/'program.rap'
        path.write_bytes(source.encode())
        try:
            plan, spec = plan_source(path, Path(tmp))
        except ValueError:
            return cpp, None
    guard = "#if defined(__linux__) && defined(__ELF__) && defined(__x86_64__) && !defined(__ILP32__)"
    def block(features):
        code, params = assembly(spec, plan['inputs'], {'features':features})
        code = code.replace('.text\n.globl raptor_run', '.pushsection .text\n.local raptor_run')
        code = code.replace('raptor_run', 'raptor_joint_phase')
        code = code.split('.section .note.GNU-stack',1)[0]
        return '__asm__(R"joint(\n'+code+'.att_syntax prefix\n.popsection\n)joint");\n', params
    generic, params = block([])
    if params['quotient']=='mul':
        tuned, _ = block(['BMI2'])
        generic = '#if defined(__BMI2__)\n'+tuned+'#else\n'+generic+'#endif\n'
    decl = (guard+'\nextern "C" bool raptor_joint_phase(int64_t, int64_t, int64_t*);\n'
            +generic+'#endif\n')
    def hook(m):
        return (m.group(0)+'\n'+guard+'\n    return raptor_joint_phase('
                +m.group(1)+', '+m.group(2)+', out);\n#endif')
    updated = cpp[:first.start()] + decl + pattern.sub(hook, cpp[first.start():])
    return updated, dict(rule="joint finite-state phase", target="linux-x86-64",
                         source_sha256=plan['source_sha256'], calls=len(plan['calls']),
                         prefix=spec['prefix'], period=spec['period'], stride=spec['stride'],
                         coefficient_bytes=params['table_bytes'],
                         quotient='mulx or mul' if params['quotient']=='mul' else params['quotient'])
