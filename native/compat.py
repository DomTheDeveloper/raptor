import subprocess as sp,hashlib
from pathlib import Path as P
def checkcmd(cmd):
    z=sp.run(cmd,capture_output=True,timeout=120)
    if z.returncode:raise RuntimeError((cmd,z.stderr[:300]))
    assert z.stdout
    return z.stdout
for path in sorted(P('compat').glob('*.rap')):
    a,b=[checkcmd([d+'/raptorc',str(path),'--emit-c']) for d in ('before','raptor')]
    assert a==b
    print(path.name,len(a),hashlib.sha256(a).hexdigest(),flush=True)
print('C emission matched in all cases')
