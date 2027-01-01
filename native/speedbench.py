"""Compare two native toolchains with their corresponding manual C kernels."""
from common import P, probe, sp, build_cmd, inputfile, allapps, digest
import csv, hashlib, json, os, random, sys, zlib

cases = [(a, d) for a in allapps + ['members'] for d in ('base', 'fresh')]
cases.append(('video', 'long'))
labels = ('prior', 'prior-c', 'raptor', 'c')
out = P('work/speed.out')


def binary(app, index):
    return ('reference/' if index < 2 else 'bin/') + app + ('-hand' if index % 2 else '-native')


def build():
    for a in allapps + ['members']:
        for i, compiler in [(0, 'wide'), (2, 'raptor')]:
            sp.run([compiler+'/raptorc', 'programs/'+a+'.rap', '--pipeline', binary(a,i)], check=True)
            if a == 'members':
                cmd = ['gcc','-O3','-march=native','-fPIC','-fwrapv','-ffunction-sections',
                       '-fdata-sections','-DPAIR128','-DAPP=4','labs/manual.c',
                       compiler+'/verified/io/members.o',
                       '-Wl,--gc-sections,--build-id=none,--rosegment,-z,nosectionheader,-z,pack-relative-relocs',
                       '-s','-pthread','-lz','-l:libdeflate.so.0','-o',binary(a,i+1)]
            else:
                cmd = [s.replace('raptor/verified/', compiler+'/verified/')
                       for s in build_cmd(a, 'hand', binary(a,i+1))]
            sp.run(cmd, check=True)
    sp.run(['ffmpeg','-v','error','-nostdin','-stream_loop','2','-i','work/fresh.mkv',
            '-map','0:v','-c','copy','-y','work/long.mkv'],check=True)


def specialize():
    # Rebuild the previous opt-in driver as well as the new one. Ordinary
    # images are used only for the ABI and standalone loop checks above.
    previous = P('work/previous-control.c')
    previous.write_text(P('labs/specialized.c').read_text().replace(
        '#include "manual.c"', P('labs/manual.c').read_text()).replace(
        '../raptor/verified/', '../wide/verified/'))
    compile_drivers('wide',0,str(previous))
    compile_drivers('raptor',2,'labs/specialized.c')


def compile_drivers(tree,index,control):
    io = tree+'/verified/io/'
    extra = {'sqlite': [io+'sqlite3.o','-lm','-ldl','-pthread'],
             'video': ['-ldl','-lcrypto','-l:libdeflate.so.0'],
             'gzip': ['-DRP_FAST_CRC','-DHAVE_HIDDEN','-fvisibility=hidden',io+'word-zutil.o',io+'queue_trees.o','-l:libdeflate.so.0','-lz'],
             'members': ['-lz','-l:libdeflate.so.0'],
             'fastgzip': ['-lz','-l:libdeflate.so.0']}
    extra['gzip'].append('-DRP_WIDE_MATCH')
    for name in ('members','fastgzip'):
        extra[name].append('-DRP_WIDE_COPY')
    if index == 2:
        if os.environ.get('RAPTOR_MEMBER_ENCODER') == '1':
            extra['members'].append('-DRP_MEMBER_ENCODER')
        extra['fastgzip'].append('-DRP_DRAIN')
    stats = {}
    for a, app in zip(allapps+['members'], [1,2,3,5,4]):
        manual = ['gcc','-Wl,--gc-sections','-pthread','-std=gnu11','-O3','-march=native',
                  '-fPIC','-fwrapv','-ffunction-sections','-fdata-sections','-I'+io,'-Iupstream','-Ilabs',
                  '-DAPP='+str(app), *(['-DPAIR128'] if app!=1 else []),control,
                  '-s','-Wl,--build-id=none,--rosegment,-z,nosectionheader,-z,pack-relative-relocs',
                  *extra[a],'-o',binary(a,index+1)]
        driver = [tree+'/raptorc','programs/'+a+'.rap','--pipeline']
        ordinary = digest(binary(a,index))
        for variant, cmd in [('prepared', [*driver, 'work/prepared']),
                             ('specialized', ['env','RAPTOR_SPECIALIZE=1',*driver,binary(a,index)]),
                             ('manual',manual)]:
            stats[a+'-'+variant] = probe(cmd,'build')
        assert digest('work/prepared') == ordinary
        assert digest(binary(a,index)) != digest('work/prepared')
        print('PASS specialized build',tree,a,flush=True)
    P('work/builds.json' if index else 'work/prior-builds.json').write_text(json.dumps(stats,indent=2)+'\n')


def source(a,d):
    if d == 'long':
        return 'work/long.mkv'
    return inputfile('gzip' if a == 'members' else a, d)


def validate(a,d,raw):
    stem = 'results/' + ('' if d == 'base' else 'fresh-')
    if a == 'sqlite':
        assert raw == P(stem+'sql.expect').read_bytes()
    elif a == 'video':
        want = json.loads(P(stem+'ffmpeg.expect').read_text()) * (3 if d == 'long' else 1)
        lines = [l.split(',') for l in raw.decode().splitlines() if not l.startswith('#')]
        assert [int(l[1]) for l in lines] == list(range(len(want)))
        assert [l[-1].strip() for l in lines] == want
    else:
        result = hashlib.sha256()
        count = (16 if d == 'base' else 24) if a == 'members' else 1
        for _ in range(count):
            dec = zlib.decompressobj(31)
            payload = dec.decompress(raw) + dec.flush()
            assert dec.eof and (a != 'members' or len(payload) == 524288)
            result.update(payload)
            raw = dec.unused_data
        assert not raw and result.hexdigest() == P(stem+'gzip.expect').read_text().strip()


def check_workers():
    for a,d in [('members','base'), ('gzip','fresh'), ('video','long')]:
        src = source(a,d)
        expect = sp.check_output([binary(a,0),src])
        validate(a,d,expect)
        for n in ('1','2','3','4','0','invalid'):
            env = dict(os.environ, RAPTOR_THREADS=n)
            assert sp.check_output([binary(a,2),src],env=env,timeout=30) == expect
        if a == 'members':
            for flag in ('RAPTOR_SMALL','RAPTOR_STREAM'):
                assert sp.check_output([binary(a,2),src],env=dict(os.environ,**{flag:'1'})) == expect
        print('PASS worker settings and exact bytes',a,flush=True)
    # Five 4K packets leave one unmatched packet after two worker submissions.
    sp.run(['ffmpeg','-v','error','-nostdin','-i','work/fresh.mkv','-map','0:v','-c','copy',
            '-frames:v','5','-y','work/odd.mkv'],check=True)
    p = sp.run([binary('video',2),'work/odd.mkv'],stdout=sp.DEVNULL,stderr=sp.PIPE,timeout=30)
    assert p.returncode == 3
    print('PASS unmatched 4K packet',flush=True)
    src = P('work/input.gz').read_bytes()
    bad = P('work/corrupt.gz')
    for a in ('members','gzip','fastgzip'):
        for data in (src[:-1], src+b'junk', src+src[:-4],src[:-8]+bytes(8)):
            bad.write_bytes(data)
            p = sp.run([binary(a,2),bad],stdout=sp.DEVNULL,stderr=sp.PIPE,timeout=30)
            assert p.returncode == 3
        with open('/dev/full','wb') as full:
            p = sp.run([binary(a,2),'work/input.gz'],stdout=full,stderr=sp.PIPE,timeout=30)
            assert p.returncode == 3
        print('PASS late input and output failures',a,flush=True)


def output_key(a,d,i):
    # Compare exact bytes across generations except for the fastgzip contract.
    # In that mode both encodings are checked against the same payload digest.
    return a+'-'+d+('-current' if a=='fastgzip' and i>=2 else '')


def race():
    blocks = int(os.getenv('RAPTOR_BENCH_BLOCKS', '5'))
    if blocks < 1:
        raise ValueError('At least one complete block is required')
    rng = random.Random(501013)
    expected = {}
    meta = dict(blocks=blocks,seed=501013,cpus=sorted(os.sched_getaffinity(0)), inputs={}, programs={}, outputs={}, sizes={})
    for a,d in cases:
        src = source(a,d)
        meta['inputs'][src] = digest(src)
        for i in range(4):
            path = binary(a,i)
            meta['programs'][path] = dict(bytes=P(path).stat().st_size,sha256=digest(path))
            raw = sp.check_output([path,src])
            validate(a,d,raw)
            key = output_key(a,d,i)
            meta['sizes'][key] = len(raw)
            checksum = hashlib.sha256(raw).hexdigest()
            assert checksum == expected.setdefault(key,checksum)
    meta['outputs'] = expected
    P('work/machine.json').write_text(json.dumps(meta,indent=2)+'\n')
    with open('work/runs.csv','w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['app','dataset','round','position','variant','wall_ms','cpu_ms','peak_kib','exe_bytes'])
        for block in range(blocks):
            tasks = cases.copy()
            rng.shuffle(tasks)
            for a,d in tasks:
                permutation = list(range(4))
                rng.shuffle(permutation)
                for j in range(4):
                    for pos,k in enumerate([0,1,3,2]):
                        i = permutation[(j+k)%4]
                        path = binary(a,i)
                        with out.open('wb') as dest:
                            t = probe([path,source(a,d)], 'speed',dest)
                        assert digest(out) == expected[output_key(a,d,i)],(a,d,i)
                        writer.writerow([a,d,4*block+j,pos,labels[i],t['wall_ms'],t['cpu_ms'],
                                         t['kib'],P(path).stat().st_size])
                f.flush()
            print('PASS balanced block',block+1,flush=True)


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Enable Python assertions')
    {'build':build, 'specialize':specialize, 'check':check_workers, 'run':race}[sys.argv[1]]()
