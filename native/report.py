from common import *
from statistics import median
import csv,html,platform
def get(n):return json.loads((R/(n+'.json')).read_text())
def save(n,d):(R/(n+'.json')).write_text(json.dumps(d,indent=2))
def command(*a):return sp.check_output(a,text=True).strip()
versions=dict(before='Prior RAPTOR',oldc='Prior C',native='New RAPTOR',hand='Tuned C')
names=dict(sqlite='SQLite',video='FFmpeg',gzip='gzip',fastgzip='fastgzip')
cpu=next(s.split(':')[-1].strip() for s in P('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name'))
machine=dict(model=cpu,core=os.environ.get('CPU','3'),kernel=platform.release(),gcc=command('gcc','--version').splitlines()[0],ffmpeg=command('ffmpeg','-version').splitlines()[0],python=platform.python_version())
save('machine',machine)
runs=get('run')
batch=get('batch')
assert len(runs)==512 and len(batch)==32
def fmt(x):return f'{x:,.2f}'
def table(headers,rows):
    return '<div><table><thead><tr>'+''.join('<th>'+c+'</th>' for c in headers)+'</tr></thead><tbody>'+''.join('<tr>'+''.join('<td>'+str(c)+'</td>' for c in r)+'</tr>' for r in rows)+'</tbody></table></div>'
def paired(a,b):
    assert len(a)==len(b)
    rng=random.Random(548961)
    def measure(ix):return median(a[i] for i in ix)/median(b[i] for i in ix)
    n=len(a)
    ratios=sorted(measure(rng.choices(range(n),k=n)) for i in range(4000))
    return [measure(range(n)),ratios[100],ratios[3899]]
def label(p):
    return '%.3f× &nbsp;[%.3f, %.3f]'%tuple(p)
out={};body=''
for a in allapps:
    rows=[]
    comp=[]
    out[a]={}
    for tag in ['base','fresh']:
        rs=[r for r in runs if r['app']==a and r['dataset']==tag]
        assert len(rs)==64 and len(set(r['sha'] for r in rs))==1
        obs={}
        for v in kinds:
            data=sorted([r for r in rs if r['version']==v],key=lambda r:r['trial'])
            assert [r['trial'] for r in data]==list(range(16))
            for r in data:
                r['executable_bytes']=P(exe(a,v)).stat().st_size
                r['binary_sha']=digest(exe(a,v))
            obs[v]=data
        result=out[a][tag]={}
        for k,n in [('wall_ms','Elapsed · ms'),('kib','Peak RSS · KiB'),('executable_bytes','Executable · bytes'),('cpu_ms','CPU · ms')]:
            numbers={v:[r[k] for r in obs[v]] for v in kinds}
            vals={v:median(numbers[v]) for v in kinds}
            gap=[median(numbers['native'][i:i+4])-median(numbers['hand'][i:i+4]) for i in range(0,16,4)]
            w=sum(x<0 for x in gap)
            item=result[k]=dict(medians=vals,delta_pct=(vals['native']/vals['before']-1)*100,wins=w,batch_gaps=gap)
            if k=='wall_ms':
                for v in ['hand','before']:item['ratio_'+v]=paired(numbers['native'],numbers[v])
                comp.append(['Original' if tag=='base' else 'Second',label(item['ratio_before']),label(item['ratio_hand'])])
            if tag=='fresh' and k=='executable_bytes':continue
            rows.append([('Original' if tag=='base' else 'Second') if k!='executable_bytes' else 'Both',n]+[fmt(x) if 'ms' in k else f'{x:,.0f}' for x in vals.values()]+[f"{item['delta_pct']:+.1f}%",f'{w}/4' if any(gap) else 'Tie'])
        print(a,tag,[(k,[round(z,2) for z in x['medians'].values()],round(x['delta_pct'],2),x['wins']) for k,x in result.items() if k!='cpu_ms'],comp[-1])
    body+='<section><h2>'+names[a]+'</h2>'+table(['Input','Metric']+list(versions.values())+['Change','Wins'],rows)+table(['Elapsed ratios','New / prior RAPTOR','New / tuned C'],comp)+'</section>'
brows=[]
for v in ['native','hand']:
    med={}
    for mode in ['two','batch']:
        data=[r for r in batch if r['mode']==mode and r['version']==v]
        assert len(data)==8
        med[mode]=[r['wall_ms'] for r in data]
        for r in data:
            r.update(app='video',dataset='both',phase=mode,executable_bytes=P(exe('video',v)).stat().st_size,binary_sha=digest(exe('video',v)))
        brows.append([versions[v],'Two processes' if mode=='two' else 'One batch',fmt(median(med[mode])),fmt(median(med[mode])/2),f"{median(r['kib'] for r in data):,.0f}"])
    out[v+'_batch']=paired(med['batch'],med['two'])
assert len(set(r['sha'] for r in batch))==1
print(brows,out['native_batch'])
body+='<section><h2>Two video jobs</h2>'+table(['Implementation','Execution','Both clips · ms','Per clip · ms','Peak KiB'],brows)+'<p>Both jobs decode and hash ten 4K frames in total. The two-process measurement adds elapsed times and takes the larger peak RSS. Batch mode starts the library once and resets the frame numbers for each clip. Both modes produced identical framehash documents.</p></section>'
save('summary',out)
with open('Raptor_Runtime.csv','w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(runs[0])+['mode'],lineterminator='\n');w.writeheader();w.writerows(runs+batch)
P('Raptor_Runtime.html').write_text(P('template.html').read_text().replace('@data',body).replace('@machine',html.escape(' · '.join([cpu,'core '+str(machine['core']),machine['gcc'],machine['ffmpeg'].split(' Copyright')[0]]))))
