"""Lower the selected basis to a Rust iterator over precisely the live columns."""
import rows,native

def emit(vs,basis):
    trees=[vs[i]['tree'] for i in basis]
    if not all(map(native.word_ok,trees)):
        return None
    nodes=set().union(*(rows.tree_nodes(t) for t in trees))
    live=[x for x in ['q','p'] if x in nodes]
    lines=['#![no_std]','// Internal entry. The generated caller checks every term and partial sum',
           '// and supplies immutable column extents plus a separate output array.',
           '#[no_mangle]','pub unsafe extern "C" fn fast_rust(_qs:*const i32,_ps:*const i32,_n:usize,_out:*mut i64) {']
    for x in live:lines.append(f'    let {x}s=core::slice::from_raw_parts(_{x}s,_n);')
    for j in range(len(trees)):lines.append(f'    let mut s{j}=0i64;')
    if live:
        lines.append('    for '+('(&a,&b) in qs.iter().zip(ps)' if len(live)==2 else f'&a in {live[0]}s')+' {')
        for arg,x in zip('ab',live):lines.append(f'        let {x}={arg} as i64;')
        mapping={}
        for j,t in enumerate(trees):
            for v in rows.ordered(t):
                if v in mapping:continue
                if type(v)==str:mapping[v]=v
                elif type(v)==int:mapping[v]=f'({v}i64)' if v<0 else f'{v}i64'
                else:
                    op,left,right=v
                    name=f'u{len(mapping)}'
                    lines.append(f'        let {name}={mapping[left]} {op} {mapping[right]};')
                    mapping[v]=name
            lines.append(f'        s{j}+={mapping[t]};')
        lines.append('    }')
    for j in range(len(trees)):lines.append(f'    *_out.add({j})=s{j};')
    return '\n'.join(lines+['}'])+'\n'
