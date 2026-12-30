import admission
"""Derive one scan for many expressions on the same immutable input."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import rows,native

def coordinates(cols, target):
    # Exact sparse elimination. Never accept a fractional reconstruction.
    pivots={}
    for j,col in enumerate(cols):
        p={k:F(a) for k,a in col.items()}
        v=[F(int(j==i)) for i in range(len(cols))]
        for key,(b,w) in pivots.items():
            a=p.get(key,0)
            if a:
                p=rows.add(p,b,-a)
                v=[x-a*y for x,y in zip(v,w)]
        if not p:continue
        key=max(p);a=p[key]
        pivots[key]=({k:x/a for k,x in p.items()},[x/a for x in v])
    p=target.copy();z=[F(0)]*len(cols)
    for key,(b,w) in pivots.items():
        a=p.get(key,0)
        if a:
            p=rows.add(p,b,-a)
            z=[x+a*y for x,y in zip(z,w)]
    if p or any(x.denominator!=1 for x in z):return None
    return list(map(int,z))

def derive(vs):
    # Row count is free. Prefer inexpensive queries as generators.
    cols=[rows.const(1)];basis=[];answers={}
    for j in sorted(range(len(vs)),key=lambda i:(rows.complexity(vs[i]['tree']),i)):
        p=vs[j]['poly']
        c=coordinates(cols,p)
        if c is None:
            c=[0]*len(cols)+[1]
            cols.append(p);basis.append(j)
        answers[j]=c
    coeff=[answers[i]+[0]*(len(cols)-len(answers[i])) for i in range(len(vs))]
    return basis,coeff

def witness(vs,basis):
    if len(basis)!=2:return
    def pair(q,p):
        return tuple(sum(val*q**x*p**y for (x,y),val in vs[j]['poly'].items()) for j in basis)
    a,b=pair(0,0)
    for u,v in product(product([1,0,-1,2],repeat=2),repeat=2):
        c,d=pair(*u);e,f=pair(*v)
        if (c-a)*(f-b)!=(d-b)*(e-a):return u,v

def proof(vs,basis,coeff):
    lines=['import Kernel','open Kernel','set_option maxHeartbeats 2000000',
           'set_option linter.unusedVariables false']
    def add(*args):lines.extend(args)
    claims=[];goals=[]
    for j,c in enumerate(coeff):
        ts=[f'Plan{i}.term' for i in basis]
        parts=['(xs.length : Int)']+[f'(xs.map {x}).sum' for x in ts]
        result=' + '.join(f'({k} : Int) * {t}' for k,t in zip(c,parts) if k) or '0'
        used=[x for x,k in zip(ts,c[1:]) if k]
        terms=list(dict.fromkeys([f'Plan{j}.term']+used))
        goals.append(f'Plan{j}.source xs = {result}')
        add(f'theorem reconstruct{j} (xs : List Row) : {goals[-1]} := by',
            f'  rw [Plan{j}.fold_ok, Plan{j}.fused, stream]',
            '  induction xs with','  | nil => simp','  | cons r rs ih =>',
            '    simp only [List.map_cons, List.sum_cons'+(', List.length_cons, Int.natCast_succ' if c[0] else '')+']',
            '    simp only ['+', '.join(terms)+'] at *','    grind')
        claims.append(f'reconstruct{j}')
    w=witness(vs,basis)
    if w:
        i,j=basis
        def row(r):return '('+str(r[0])+', '+str(r[1])+')'
        # If both answers were affine in just one common scalar and the
        # length, the three singleton outputs would have zero determinant.
        add('theorem needTwo (h : Row → Int) (a b c d : Int)',
            f'    (hx : ∀ r, Plan{i}.term r = a * h r + b)',
            f'    (hy : ∀ r, Plan{j}.term r = c * h r + d) : False := by',
            '  have line (x y z : Row) :',
            f'      (Plan{i}.term x - Plan{i}.term z) * (Plan{j}.term y - Plan{j}.term z) =',
            f'      (Plan{j}.term x - Plan{j}.term z) * (Plan{i}.term y - Plan{i}.term z) := by',
            '    rw [hx, hx, hy, hy, hy, hx]','    grind',
            f'  have absurd := line {row(w[0])} {row(w[1])} (0,0)',
            f'  simp [Plan{i}.term, Plan{j}.term] at absurd')
        claims.append('needTwo')
    add('theorem optimized (xs : List Row) :',
        '    '+' ∧ '.join('('+goal+')' for goal in goals)+' := by',
        '  exact ⟨'+', '.join(f'reconstruct{j} xs' for j in range(len(vs)))+'⟩')
    for claim in claims+['optimized']:add('#print axioms '+claim)
    return '\n'.join(lines)+'\n'


def emit(vs,basis,coeff):
    # All fixed-width operations below belong to the previously checked row
    # plans. Only the accumulation loops are merged. Reconstruct over Z.
    trees=[vs[i]['tree'] for i in basis]
    ready=all(map(native.word_ok,trees))
    used=set().union(*(rows.tree_nodes(t) for t in trees))
    header=['#include <cstdint>','#include <cstddef>','#include <array>','using std::size_t;',
            f'constexpr size_t WIDTH={len(basis)}, OUTPUTS={len(vs)};']
    if ready:
        body=['extern "C" void fast_shared(const int32_t *qs,const int32_t *ps,size_t n,int64_t *out){',
              '    (void)qs; (void)ps; (void)n; (void)out;']
        for i in range(len(trees)):body.append(f'    int64_t a{i}=0;')
        if trees:body.append('    for(size_t i=0;i<n;i++){')
        for i,t in enumerate(trees):
            lines,m=native.names(t,'word')
            body+=['        {']+['        '+s for s in lines]+[f'            a{i}+={m[t]};','        }']
        if trees:body.append('    }')
        body+=[f'    out[{i}]=a{i};' for i in range(len(trees))]+['}']
        header+=['#ifdef RAPTOR_RUST','extern "C" void fast_rust(const int32_t*,const int32_t*,size_t,int64_t*);',
                 '#define fast_shared fast_rust','#else']+body+['#endif']
    decl=['#include "kernel.cpp"','#include <gmpxx.h>','using Big=mpz_class;',
          '#define USE_Q '+str(int('q' in used)),'#define USE_P '+str(int('p' in used)),
          '#define HAS_WORD '+str(int(ready)),
          'using Sums=std::array<Big,WIDTH>;','using Answers=std::array<Big,OUTPUTS>;',
          'static void exact(Sums& s,const Big& q,const Big& p){ (void)s; (void)q; (void)p;']
    for i,t in enumerate(trees):
        lines,m=native.names(t,'exact')
        decl+=['  {']+lines+[f'    s[{i}] += {m[t]};','  }']
    decl+=['}']
    if ready:decl+=admission.emit(trees)
    decl+=['void reconstruct(const Sums& s, const Big& n, Answers& out){(void)s;(void)n;']
    for j,c in enumerate(coeff):
        xs=['n']+[f's[{k}]' for k in range(len(trees))]
        rhs=' + '.join((x if a==1 else 'Big("'+str(a)+'",10)*'+x) for a,x in zip(c,xs) if a) or '0'
        decl.append(f'    out[{j}] = {rhs};')
    decl+=['}']
    driver=Path(__file__).with_name('driver.inc').read_text()
    # Keep the exact same validation/decoding policy as the individual driver.
    def replace(old,new):
        nonlocal driver
        if driver.count(old)!=1:raise ValueError('TemplateError — unexpected driver layout')
        driver=driver.replace(old,new)
    replace('Big s=0;','Sums s{}; Big count=0;')
    replace('s+=(long)FAST(q.data(),p.data(),n);',
            'std::array<int64_t,WIDTH> tmp{};\n            fast_shared(q.data(),p.data(),n,tmp.data());\n            for(size_t j=0;j<WIDTH;j++)s[j]+=tmp[j];')
    replace('s+=exact(USE_Q?q[i]', 'exact(s,USE_Q?q[i]')
    replace('s+=exact(USE_Q?wide(a)', 'exact(s,USE_Q?wide(a)')
    replace('widened++;','widened++;count++;')
    replace('Q=P=0;n=0;', 'count+=n;Q=P=0;n=0;')
    replace('std::cout<<b.s<<"\\n"<<std::flush;',
            'Answers ans{}; reconstruct(b.s,b.count,ans);\n    for(auto& a:ans)std::cout<<a<<"\\n";\n    std::cout<<std::flush;')
    plan=dict(name='Shared',kind='bundle',outputs=[v['name'] for v in vs],
              bases=[vs[i]['name'] for i in basis],admission=[admission.metadata(t) for t in trees] if ready else None,features=['length']+[rows.render(t) for t in trees],
              reconstruction=coeff,word_available=ready,minimum_two_proved=bool(witness(vs,basis)),
              passes_over_typed_rows=int(bool(trees)),retained_columns=sorted(used & {'q','p'}),
              work='one pass per decoded block, arbitrary-precision reconstruction once per file')
    return '\n'.join(header)+'\n','\n'.join(decl)+'\n'+driver+'\n',plan
