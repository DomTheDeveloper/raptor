from common import *
pin(3)
inputs=[inputfile('video',k) for k in ('base','fresh')]
ref=b''.join(sp.check_output([exe('video','before'),f]) for f in inputs)
rows=[]
jobs=list(itertools.product(['native','hand'],['batch','two']))
rng=random.Random(8812)
for turn in range(-1,8):
    if turn%4==0:rng.shuffle(jobs)
    for v,mode in jobs:
        prog=exe('video',v)
        args=[[prog,'--batch',*inputs]] if mode=='batch' else [[prog,i] for i in inputs]
        with open('work/framehash','wb') as out:
            records=[probe(x,'batch',out) for x in args]
        assert P('work/framehash').read_bytes()==ref
        row=dict(mode=mode,version=v,trial=turn,wall_ms=sum(r['wall_ms'] for r in records),
                 kib=max(r['kib'] for r in records),cpu_ms=sum(r['cpu_ms'] for r in records),sha=digest('work/framehash'))
        if turn>=0:rows.append(row)
    jobs=jobs[1:]+jobs[:1]
    print('batch round',turn,flush=True)
for v in ('hand','native'):
    r=sp.run([exe('video',v),'--batch',inputs[0],'work/nonexistent',inputs[1]],capture_output=True)
    assert r.returncode in (2,3) and r.stdout==sp.check_output([exe('video','before'),inputs[0]])
(R/'batch.json').write_text(json.dumps(rows,indent=1))
