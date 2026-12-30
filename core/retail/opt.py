"""Fuse guarded signed-decimal recognition and exact bilinear row reductions.

Called on regenerated compiler outputs, never on user-supplied C++.  All
coefficient multiplication happens in GMP *after* each bounded block scan.
"""
import hashlib
import json
from pathlib import Path

SIZE, Q, P = 65536, 6, 26
BASIS = ((0,0), (1,0), (0,1), (1,1))
TERMS = ('long(count)', 'exact_acc(sumq)', 'exact_acc(sump)', 'exact_acc(sumprod)')


def polynomial(dag):
    if type(dag) is int:
        return {(0,0):dag} if dag else {}
    if dag=='q': return {(1,0):1}
    if dag=='p': return {(0,1):1}
    if not isinstance(dag,list) or len(dag)!=3: return None
    op,a,b=dag
    a,b=polynomial(a),polynomial(b)
    if a is None or b is None: return None
    if op=='*':
        c={}
        for (i,j),x in a.items():
            for (k,l),y in b.items():
                key=(i+k,j+l)
                if key not in BASIS: return None
                c[key]=c.get(key,0)+x*y
    elif op in ('+','-'):
        c=a.copy()
        for key,y in b.items():
            c[key]=c.get(key,0)+(y if op=='+' else -y)
    else: return None
    return {k:v for k,v in c.items() if v}


def _expr(coeffs):
    # Even a large integer literal does not participate in machine arithmetic.
    return ' + '.join(x if k==1 else f'Big("{k}",10)*{x}'
                      for x,k in zip(TERMS,coeffs) if k) or '0'


def optimize(files):
    plan=json.loads(files['plan.json'])
    body=[]
    if plan['kind']=='rows':
        row=polynomial(plan['dag'])
        if row is None: return dict(files)
        matrix=[[row.get(k,0) for k in BASIS]]
        body.append('b.s += '+_expr(matrix[0])+';')
    elif plan['kind']=='bundle':
        features=plan['features']
        if not features or features[0]!='length': return dict(files)
        forms={'q':1,'p':2,'(p * q)':3,'(q * p)':3}
        if any(t not in forms for t in features[1:]): return dict(files)
        matrix=[[int(i==forms[t]) for i in range(4)] for t in features[1:]]
        body.append('b.count += long(count);')
        body.extend(f'b.s[{i}] += {_expr(m)};' for i,m in enumerate(matrix))
    else: return dict(files)

    limits=[SIZE,SIZE*(10**Q-1),SIZE*(10**P-1),SIZE*(10**Q-1)*(10**P-1)]
    if not (0<Q<19 and 18<P<=38 and 0<SIZE<2**32 and max(limits)<2**127):
        raise ValueError('Unproved accumulator bound')
    scanner=Path(__file__).with_name('stream.inc').read_text()
    for label,value in (('BYTES',SIZE),('Q',Q),('P',P),('MERGE','\n    '.join(body))):
        scanner=scanner.replace('@'+label+'@',str(value))
    cpp=files['main.cpp'].decode()
    if cpp.count('struct Batch{')!=1 or cpp.count('int run(int argc')!=1:
        raise ValueError('Unknown reduction runtime')
    cpp=cpp.replace('struct Batch{','struct Batch{\n    size_t direct=0;')
    cpp=cpp.replace('int run(int argc',scanner+'\nint run(int argc')
    left=cpp.index('    std::string line;\n    while(std::getline(data,line))')
    right=cpp.index('    if(data.bad()',left)
    cpp=cpp[:left]+r'''    if(!fused_decode(b,data)){std::cerr<<"NumberFormatError\n";return 2;}
'''+cpp[right:]
    cpp=cpp.replace('<<b.widened<<','<<b.widened<<" direct_rows="<<b.direct<<')
    result=dict(files)
    result['main.cpp']=cpp.encode()
    plan['generated_sha256']['main.cpp']=hashlib.sha256(result['main.cpp']).hexdigest()
    plan['fast_scan']=dict(kind='bilinear',chunk_bytes=SIZE,digit_caps=[Q,P],
        basis=['1','q','p','q*p'],basis_peak=limits,coefficients=matrix,
        in_chunk='signed i128',merge='GMP',fallback='original exact row decoder')
    verify_scan(plan)
    result['plan.json']=(json.dumps(plan,sort_keys=True,indent=2)+'\n').encode()
    return result

def verify_scan(plan):
    """Check exact coefficients with a separate degree-and-samples argument."""
    f=plan['fast_scan']
    def require(test):
        if not test:
            raise ValueError('Invalid fused scan certificate')
    require(f['kind']=='bilinear' and f['basis']==['1','q','p','q*p'])
    require(f['digit_caps']==[6,26] and f['chunk_bytes']==65536)
    require(f['in_chunk']=='signed i128' and f['merge']=='GMP')
    require(f['fallback']=='original exact row decoder')
    q,p=(10**d-1 for d in f['digit_caps'])
    bounds=[f['chunk_bytes']*m for m in [1,q,p,q*p]]
    require(bounds==f['basis_peak'] and max(bounds)<(1<<127))
    require(q<(1<<63) and 10**18-1<(1<<63) and p<(1<<127))
    # No native coefficient products. Signs, counts and 26-digit prices are
    # applied in range. Integer addition of the chunk totals is commutative.
    if plan['kind']=='rows':
        exprs=[plan['dag']]
    else:
        require(plan['kind']=='bundle' and plan['features'][0]=='length')
        specs={'q':'q','p':'p','(p * q)':['*','p','q'],'(q * p)':['*','q','p']}
        exprs=[specs[x] for x in plan['features'][1:]]
    def degree(x):
        if type(x) is int:return (0,0)
        if x=='q':return (1,0)
        if x=='p':return (0,1)
        op,a,b=x
        require(op in ('*','+','-'))
        return tuple((i+j if op=='*' else max(i,j)) for i,j in zip(degree(a),degree(b)))
    def ev(x,u,v):
        if type(x) is int:return x
        if x=='q':return u
        if x=='p':return v
        op,l,r=x
        a,b=ev(l,u,v),ev(r,u,v)
        return {'+':a+b,'-':a-b,'*':a*b}[op]
    require(len(exprs)==len(f['coefficients']))
    for expr,row in zip(exprs,f['coefficients']):
        require(max(degree(expr))<=1 and len(row)==4 and all(type(c) is int for c in row))
        a,b,c,d=row
        for u,v in ((0,0),(0,1),(1,0),(1,1)):
            require(ev(expr,u,v)==a+b*u+c*v+d*u*v)
    return dict(rule='bilinear coefficient identity on the Boolean square and signed chunk bounds',
                expressions=len(exprs),evaluation_points_per_expression=4,
                bound=max(bounds),signed_bits=128)
