"""Integer checks for image plan parameters. Does not execute JS or emitted C."""
from collections import Counter

def check(test,reason):
    if not test:
        raise ValueError('image schedule: '+reason)

def _division(v,d,u):
    kind=v['kind']
    m,k,s=v['multiplier'],v['shift'],v['scale']
    check(all(type(x)==int for x in [m,k,s]) and 0<k<=39 and s==(1<<k) and m>0,'invalid scale')
    e=m*d-s
    if kind=='ceiling-f32':
        # Product rounds upward by at most 1/65536 below 256. The exact
        # multiplier's excess error plus that allowance must stay below 1/d.
        check(v['ulpDenominator']==65536 and m<=2**24 and u<2**24 and 25<=k<=39,'inexact float inputs')
        check(0<=e<d and u*e*65536+s*d<s*65536,'float reciprocal error')
        return 'directed f32 error < 1/divisor'
    check(u*m<2**32,'reciprocal product overflow')
    if kind=='ceiling':
        check(0<=e<d and u*e<s,'integer reciprocal error')
        return 'integer excess < 1/divisor'
    check(kind=='floor-and-correct' and -d<e<=0 and u<s,'unbounded correction')
    return 'floor reciprocal deficit < 1 with one correction'

def _verify(c):
    h,w=c['input']
    oh,ow=c['output']
    kh,kw=c['window']
    d=c['divisor']
    a=c['offset']
    check(all(type(x)==int and x>0 for x in (h,w,oh,ow,kh,kw,d)),'invalid sizes')
    check(oh+kh-1==h and ow+kw-1==w and h*w<2**31,'coverage')
    check(type(a)==int and d==kh*kw and a==d//2,'normalization')
    u=d*255+a
    check(u<2**32 and c['bounds']==dict(columnMax=kh*255,sumMax=d*255,numeratorMax=u,pixelMax=255),'bounds')
    col=1 if kh==1 else (2 if kh*255<2**16 else 4)
    s=c['schedule']
    kind=s['kind']
    direct=kind=='direct'
    check(c['strategy']==('direct' if direct else 'rolling'),'strategy')
    reads=oh*ow*d if direct else w*(kh+2*(oh-1))
    check(c['columnBytes']==col and col*w<=262144 and c['scratchBytes']==(0 if direct else col*w),'column storage')
    check(c['sourceReads']==(str(reads) if reads>2**53-1 else reads),'source read model')
    out=dict(kind=kind,column_max=255*kh,numerator_max=u)
    if kind in ['direct','scalar']:
        return out
    check(col==2 and ow>16 and s['target']=='AVX512F+BW' and s['fallback']=='scalar','target')
    lanes=s['lanes']
    check(lanes in [16,32],'invalid lanes')
    v=s['div']
    out['division']=_division(v,d,u)
    if lanes==32:
        m=v['multiplier'] << max(0,16-v['shift'])
        check(u<65536 and m<65536 and v['shift']<=31 and v['kind']=='ceiling' and ow>=33,'u16 multiply-high')
    if kind in ['tree','prefix']:
        check((kind=='tree')==(lanes==32 and kw<=8),'archived strategy')
        return out
    check(w%32==0 and ow>=64 and kh>=2,'full vector row')
    if kind=='strip7':
        check(lanes==32 and kw==7 and w<=512 and s['blocks']==w//32,'strip dimensions')
        check(s['tail']==26 and 32*(s['blocks']-1)+s['tail']==ow,'masked store')
        # Check the disjoint column identities at block joins and final lane.
        for x in range(ow):
            offsets=[x+i for i in [0,2,4,1,3,5,6]]
            check(sorted(offsets)==list(range(x,x+kw)) and max(offsets)<w,'incorrect seven-column group')
        out.update(active_lanes=ow,masked_lanes=6,group=[0,2,4,1,3,5,6])
    else:
        check(kind=='head-scan' and lanes==16 and kw<=256 and kh*255<=32767,'signed scan')
        check(v['kind']=='ceiling-f32' and 16*kh*255<2**31,'prefix difference bound')
        head=s['head']
        check(type(head)==int and 1<=head<=4 and (ow-head)%16==0,'head or tail')
        # Coefficients for each lane after the four shift-adds.
        acc=[Counter({i:1}) for i in range(16)]
        for stride in [1,2,4,8]:
            acc=[a+acc[i-stride] if i>=stride else a for i,a in enumerate(acc)]
        check(all(a==Counter(range(i+1)) for i,a in enumerate(acc)),'prefix coefficients')
        check(ow-16+kw-1+15==w-1,'rightmost entering column')
        out.update(head=head,blocks=(ow-head)//16,max_abs_delta=255*kh,max_abs_prefix=16*255*kh)
    return out

def verify(c):
    try:
        return _verify(c)
    except (TypeError,KeyError,IndexError,AttributeError,OverflowError) as e:
        raise ValueError('malformed image certificate') from e
