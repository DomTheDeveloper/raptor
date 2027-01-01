from common import *
for a in allapps:
    if len(sys.argv)>1 and a not in sys.argv[1:]:continue
    for v in variants(a):
        out=exe(a,v)
        sp.run(build_cmd(a,v,out),check=True)
        print(out,P(out).stat().st_size,digest(out),flush=True)
        if v in ('before','native'):
            sp.run(build_cmd(a,v,'work/repeat'),check=True)
            assert digest('work/repeat')==digest(out)
