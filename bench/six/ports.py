"""Generate the same byte processing programs in six languages."""
from pathlib import Path
from functools import reduce

def span(a,b):
    return f'(x >= {a} and x <= {b})'
def either(*ps):
    return reduce(lambda x,y:f'({x} or {y})',ps)
def one_of(s):
    return either(*(f'x == {ord(c)}' for c in s))

digit,upper,lower=span(48,57),span(65,90),span(97,122)
letters=either(upper,lower)
PORTS=dict(checksum=None, lines='x == 10', zeros='x == 0', nonascii='x >= 128',
    digits=digit, printable=span(32,126), letters=letters,
    control=either('x < 32','x == 127'), continuation=span(128,191),
    whitespace=one_of(' \t\n\r'), structural=one_of('[]{}:,'),
    hexbytes=either(digit,span(65,70),span(97,102)), identifier=either(letters,digit,'x == 95'),
    base64data=either(letters,digit,one_of('+/')), unreserved=either(letters,digit,one_of('-._~')),
    csvspecial=one_of(',\r\n"'))

def generate(out):
    out.mkdir(parents=True,exist_ok=True)
    (out/'blood').mkdir(exist_ok=True)
    (out/'blood/package.blood').write_text('Package { name: "scans", version: "0.1.0", ffi: Ffi { symbols: ["bench_*"] } }\n')
    blood='namespace scans\n'
    c='#include <stdint.h>\n#include <stddef.h>\n'
    cpp='#include <algorithm>\n#include <numeric>\n'+c
    rs=''
    rattle_main='fn main(){let a=[1u8;128]; unsafe {\n'
    for name,p in PORTS.items():
        spec=f'count(data, {p})' if p else 'sum(data)'
        stmt=f'if {p}:\n            total += 1' if p else 'total += x'
        (out/f'{name}.rap').write_text(f"""# ensure result == {spec}
halt def {name}(data: text) -> int:
    var total = 0
    for x in data:
        {stmt}
    return total
""")
        expr=p.replace(' or ',' || ').replace(' and ',' && ') if p else 'x'
        sig=f'uint64_t bench_{name}(const uint8_t *data, size_t n)'
        c+=sig+' {uint64_t s=0; for(size_t i=0;i<n;i++){uint8_t x=data[i]; s+=('+expr+');} return s;}\n'
        op=f'std::count_if(data,data+n,[](uint8_t x){{return {expr};}})' if p else 'std::accumulate(data,data+n,uint64_t(0))'
        cpp+='extern "C" '+sig+' {return '+op+';}\n'
        rs+=f'''#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bench_{name}(data:*const u8,n:usize)->u64 {{
    let mut s=0u64;
    let mut i=0usize;
    while i<n {{
        let x=unsafe {{ *data.add(i) }};
        s+=({expr}) as u64;
        i+=1;
    }}
    s
}}
'''
        rattle_main+=f'println!("{{}}",bench_{name}(a.as_ptr(),128));\n'
        update='if '+expr+' { s += 1 }' if p else 's += x.to_u64()'
        blood+=f'''@export("bench_{name}") pub fn scan_{name}(data: [u8]) -> u64 {{
    let s = 0u64
    for x in data {{ {update} }}
    s
}}
'''
    for file,code in [('ports.c',c),('ports.cpp',cpp),('ports.rs',rs),('ports.rt',rs+rattle_main+'}}\n'),('blood/main.blood',blood)]:
        (out/file).write_text(code)

if __name__=='__main__':
    import sys
    generate(Path(sys.argv[1]))
