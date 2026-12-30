import admission
"""Generate a kernel, an arbitrary precision implementation, and the batch guard."""
from rows import ordered,tree_nodes,render

def names(t,mode):
    lines=[]; memo={}
    for i,x in enumerate(ordered(t)):
        if type(x)==str:
            val=x if mode!='bound' else x.upper()
        elif type(x)==int:
            if mode=='word':val=f'INT64_C({abs(x)})' if x>=0 else f'(-INT64_C({-x}))'
            else:val='Big("'+str(abs(x) if mode=='bound' else x)+'",10)'
        else:
            op,l,r=x
            if mode=='bound' and op=='-':op='+'
            val=f'{memo[l]} {op} {memo[r]}'
        if mode=='word' and type(x)==str:val=f'{x}s[i]'
        memo[x]=f'u{i}'
        lines.append('    const '+('int64_t' if mode=='word' else 'Big')+f' u{i} = {val};')
    return lines,memo

def word_ok(t):
    return all(abs(x)<2**63 for x in tree_nodes(t) if type(x)==int)

def emit(v):
    t=v['tree'];name=v['name'];nodes=tree_nodes(t);ready=word_ok(t)
    code=['#include <cstdint>','#include <cstddef>','using std::size_t;']
    if ready:
        code+=['// Internal ABI. The caller must establish the immutable extents',
               '// and peak < 2^63 before entry. No signed operation may exceed this bound.',
               f'extern "C" int64_t fast_{name}(const int32_t *qs,const int32_t *ps,size_t n)'+' {',
               '    (void)qs; (void)ps; (void)n;']
        if type(t)==int:
            if t==0:code+=['    return 0;']
            else:code+=['    // A nonzero coefficient and the guard imply n fits int64_t.',
                        f'    return int64_t(n) * ({"-" if t<0 else ""}INT64_C({abs(t)}));']
        else:
            lines,m=names(t,'word')
            code+=['    int64_t s=0;','    for(size_t i=0;i<n;i++) {']+['    '+l for l in lines]
            code+=['        s += '+m[t]+';','    }','    return s;']
        code+=['}']
    kernel='\n'.join(code)+'\n'
    calc,a=names(t,'exact')
    exact=['#include "kernel.cpp"','#include <gmpxx.h>','using Big=mpz_class;',
           'static Big exact(const Big& q,const Big& p) {','    (void)q; (void)p;']+calc+['    return '+a[t]+';','}']
    if ready:exact+=admission.emit([t])
    exact+=['#define USE_Q '+str(int('q' in nodes)),'#define USE_P '+str(int('p' in nodes)),
            '#define HAS_WORD '+str(int(ready)),f'#define FAST fast_{name}']
    reads=v['stats'].get('indexed_reads',0)+v['stats']['reductions']
    temporaries=len(v['maps'])
    stats={'row_formula':render(t),'dag':t,'retained_columns':sorted({'q','p'}&nodes),
           'mapped_arrays_removed':temporaries,'source_counts':v['stats'],
           'temporary_bytes_avoided_per_row_at_i64':8*temporaries,
           'logical_temporary_reads_plus_writes_per_row':reads+temporaries,
           'multiplications_after_per_row':sum(type(x)==tuple and x[0]=='*' for x in nodes),
           'source_index_checks_discharged_per_row':v['stats'].get('indexed_reads',0),
           'division_checks_discharged_per_row':len(v['divs']),
           'body_ops_after_per_row':sum(type(x)==tuple for x in nodes),
           'passes_over_typed_rows':0 if type(t)==int else 1,
           'word_available':ready,'admission':admission.metadata(t) if ready else None,'peak_bound_terms':[render(x,bound=True) for x in ordered(t)]+[render(t,bound=True)+' * n'],
           'work':'constant in row count after decoding' if type(t)==int else 'linear in row count for admitted word inputs',
           'boundary':'Memory counts describe materialized 64-bit arrays, excluding input columns, cache effects, compiler spills and GMP.'}
    return kernel,'\n'.join(exact)+'\n',stats
