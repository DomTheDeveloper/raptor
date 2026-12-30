"""Exact payload requests and conservative operation counts for the checked IR."""
import re,hashlib,struct
from pathlib import Path
MAX=(1<<63)-1
def pages(n):return (n+4095)//4096*4096
def shape(file):
    n=S=M=P=K=longest=F=0
    h=hashlib.sha256()
    with open(file,'rb') as src:
        for line in src:
            F+=len(line);h.update(line)
            m=re.fullmatch(rb'[+-]?([0-9]+),[+-]?([0-9]+)(?:\r?\n)?',line)
            if not m: raise ValueError('NumberFormatError — invalid pair on line '+str(n+1))
            a,b=m.end(1)-m.start(1),m.end(2)-m.start(2)
            x,y=(a+8)//9,(b+8)//9
            n+=1; S+=x+y; P+=x*y
            M=max(M,x+y);K=max(K,a+b);longest=max(longest,a,b)
    return dict(n=n,F=F,S=S,M=M,P=P,K=K,longest=longest,sha256=h.hexdigest())
def plan(s,layout,stack):
    n,F,S,M,P,K=(s[k] for k in ('n','F','S','M','P','K'))
    L=(max(1,n)-1).bit_length()
    w=0
    if layout=='matched':
        arena=48*n+8*S; mode='matched'
    elif n and s['longest']<=9 and n*10**K<=MAX:
        w=1 if K<=2 else 2 if K<=4 else 4 if K<=9 else 8
        arena=w*n;mode='packed'
    else:
        arena=16*n+4*S+4*M; mode='compact' if n else 'empty'
    if arena>MAX or F+2>MAX:raise ValueError('AddressSpaceError — allocations exceed target ABI')
    stack_bound=stack['baseBytes']+stack['perLevelBytes']*L
    return dict(shape=s,layout=mode,bytesPerPackedProduct=w or None,
        memory=dict(inputAndFormattingBytes=F+2,arenaBytes=arena,requestedPeakBytes=F+2+arena,
                    anonymousMappedBytes=pages(F+2)+pages(arena),additionalStackBound=stack_bound,
                    dynamicMappings=1+int(bool(n))),
        time=dict(upperBound='O(1 + F)' if w or not n else 'O(1 + F + P + S log(n+1))',
                  sourceDepth=1+L,sourceCalls=max(1,2*n-1),sourceProducts=n,sourceAdditions=max(0,n-1),
                  pairOpportunities=P,mergeCapacityUpperBound=S*L,
                  normalizedArithmeticWorkUpperBound=P+S*L,
                  workUnit='one schoolbook pair opportunity or one capacity limb at an internal source node. Packed execution uses n scalar products instead. This model excludes parsing, formatting and instruction constants.'))
def image(exe):
    raw=Path(exe).read_bytes()
    ph=struct.unpack_from('<Q',raw,32)[0];size,count=struct.unpack_from('<HH',raw,54)
    mapped=set();ns=False
    for i in range(count):
        kind,flags,offset,addr,_,filesz,memsz,_=struct.unpack_from('<IIQQQQQQ',raw,ph+i*size)
        if kind==0x6474e551:ns=not(flags&1)
        if kind==1:
            if flags&2 or filesz>memsz or offset+filesz>len(raw):raise ValueError('ImageError — unexpected load segment')
            mapped.update(range(addr//4096,(addr+memsz+4095)//4096))
    if not ns:raise ValueError('ImageError — stack permissions')
    return dict(fileBytes=len(raw),mappedBytes=4096*len(mapped),pageBytes=4096)
def rules(layout):
    return {'notation':{'F':'input byte count','n':'input rows','A_i, B_i':'decimal digit counts excluding sign rounded up in groups of nine per operand, including leading zeros',
        'S':'sum of A_i + B_i','M':'maximum A_i + B_i or 0','P':'sum of A_i * B_i','K':'largest sum of decimal digit counts on one row or 0','L':'ceil(log2(max(n,1)))'},
        'time':{'allAcceptedInputs':'O(1 + F + P + S log(n+1))','inFileBytes':'O(1 + F^2) worst case','boundedWidth':'O(1 + F) with packed representation or fixed operand width and bounded sum width',
        'arithmeticWork':'P + S*L upper bound in pair opportunities and merge-capacity limbs. An internal capacity is charged at most once per level.',
        'recurrence':'T(n) = T(floor(n/2)) + T(ceil(n/2)) + O(subtree limb capacity) for n >= 2, after materializing products',
        'exclusions':'No wall-clock promise. Assumes successful forward progress of I/O, memory and the host.'},
        'memory':{'layout':layout,'sourceInputs':'No numeric or row limits. Mappings must be addressable and available.',
         'packedWhen':'n > 0, each operand <= 9 decimal digits and n * 10^K <= 2^63-1. Choose signed w = 1,2,4,8 bytes at K <= 2,4,9,18 respectively.' if layout=='compact' else 'disabled for matched comparison',
         'requestedPeak':'F + 2 + (packed ? w*n : 16*n + 4*S + 4*M)' if layout=='compact' else 'F + 2 + 48*n + 8*S',
         'sizeOnly':'Dynamic bytes <= 7*F+16 for compact/packed, <= 17*F+18 for matched. n <= floor((F+1)/4), S <= floor((F+1)/2), P <= floor(S^2/4).',
         'pages':'Round F+2 and the arena separately to 4096 bytes. Executable image and stack are separate.',
         'scope':'Successful native evaluation of stable regular files. Excludes initial argv, OS, signals, host overcommit and external failures.'}}

def byte_envelope(F,layout,stack):
    """Bound any valid file of at most F bytes, including an omitted final LF."""
    if not 0<=F<=MAX-2:raise ValueError('AddressSpaceError — supply a nonnegative addressable byte count')
    n=(F+1)//4
    L=(max(n,1)-1).bit_length()
    S=(F+1)//2
    P=S*S//4
    arena=(16*(F+1) if layout=='matched' else 6*F+14) if n else 0
    return dict(inputBytesAtMost=F,rowsAtMost=n,limbsAtMost=S,sourceDepthAtMost=L+1,
                dynamicBytesAtMost=F+2+arena,dynamicPageBytesAtMost=pages(F+2)+pages(arena),
                additionalStackBytesAtMost=stack['baseBytes']+L*stack['perLevelBytes'],
                arithmeticWorkUnitsAtMost=P+S*L,
                timeUpperBound='O(1 + F^2) for arbitrary-precision input, not elapsed time',
                scope='Conservative maximum for accepted files. Initial arguments, OS and program image are separate.')
