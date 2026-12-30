"""Reduce the runtime storage guard using known facts about decoded blocks.

The native reader calls admission only on at most 4096 signed 32-bit pairs.
These bounds apply to the attempted representation, never to source int.
"""
from rows import ordered,render
LIM=2**63
MAX=2**31
ROWS=4096
def guard(t):
    nodes=ordered(t)
    expr=[render(v,'lean',True) for v in nodes]+[f'({render(t,"lean",True)} * n)']
    ceiling=[]
    just=[]
    for v in nodes:
        if isinstance(v,int):
            ceiling.append(abs(v));just.append('Nat.le_refl _')
        elif isinstance(v,str):
            ceiling.append(MAX);just.append('hq' if v=='q' else 'hp')
        else:
            op,a,b=v;i=nodes.index(a);j=nodes.index(b)
            ceiling.append(ceiling[i]*ceiling[j] if op=='*' else ceiling[i]+ceiling[j])
            just.append(('Nat.mul_le_mul' if op=='*' else 'Nat.add_le_add')+f' b{i} b{j}')
    ceiling.append(ceiling[-1]*ROWS)
    just.append(f'Nat.mul_le_mul b{len(nodes)-1} hn')
    keep=[i for i,x in enumerate(ceiling) if x>=LIM]
    return nodes,expr,ceiling,just,keep

def metadata(t):
    nodes,expr,ceil,just,keep=guard(t)
    return dict(terms=len(expr),proved_static=len(expr)-len(keep),tested=[expr[i] for i in keep],
                width=128 if max(ceil)<2**128 else 'GMP',
                largest_bound=max(ceil),rows=ROWS,max_abs_column=MAX)

def theorem(t):
    nodes,expr,ceil,just,keep=guard(t)
    lines=['theorem admission_ok (Q P n : Nat)',
           f'    (hq : Q ≤ {MAX}) (hp : P ≤ {MAX}) (hn : n ≤ {ROWS})']
    for i in keep:lines.append(f'    (test{i} : {expr[i]} < 2^63)')
    word=max(ceil)<2**128
    lines+=['    : peak Q P n < 2^63 := by']
    for i,(e,c,j) in enumerate(zip(expr,ceil,just)):
        lines.append(f'  have b{i} : {e} ≤ {c} := {j}')
    def joined(terms):
        s=terms[-1]
        for k in terms[:-1]:s='⟨'+k+', '+s+'⟩'
        return s
    narrow=joined([f'test{i}' if i in keep else f'Nat.lt_of_le_of_lt b{i} (by decide)' for i in range(len(expr))])
    lines.append('  simp only [peak, Nat.max_lt]')
    lines.append('  exact '+narrow)
    if word:
        lines+=['theorem guard_safe (Q P n : Nat)',f'    (hq : Q ≤ {MAX}) (hp : P ≤ {MAX}) (hn : n ≤ {ROWS})',
                '    : peak Q P n < 2^128 := by']
        for i,(e,c,j) in enumerate(zip(expr,ceil,just)):
            lines.append(f'  have b{i} : {e} ≤ {c} := {j}')
        lines+=['  simp only [peak, Nat.max_lt]',
                '  exact '+joined([f'Nat.lt_of_le_of_lt b{i} (by decide)' for i in range(len(expr))])]
    return lines,['admission_ok']+(['guard_safe'] if word else [])

def emit(trees):
    # Within each lexical block use only the residual tests. Constant word
    # literals fit signed int64 because word_ok is checked before emission.
    out=['static bool admitted(long qmax,long pmax,size_t count) {',
         '    (void)qmax; (void)pmax; (void)count;']
    for t in trees:
        nodes,expr,ceil,just,keep=guard(t)
        if not keep:continue
        small=max(ceil)<2**128
        ty='__uint128_t' if small else 'Big'
        out+=['    {',f'        using W={ty};','        const W limit=W(1)<<63;']
        for i,v in enumerate(nodes):
            if type(v)==int:s=str(abs(v))+'L'
            elif type(v)==str:s=v+'max'
            else:
                op,a,b=v
                s=f'g{nodes.index(a)} '+('*' if op=='*' else '+')+f' g{nodes.index(b)}'
            out.append(f'        const W g{i}={s};')
        out.append(f'        const W g{len(nodes)}=g{len(nodes)-1} * count;')
        out+=['        if ('+' || '.join(f'g{i}>=limit' for i in keep)+')return false;','    }']
    return out+['    return true;','}']
