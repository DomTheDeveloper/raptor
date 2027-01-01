from common import *
import struct,gzip,tempfile
with tempfile.TemporaryDirectory(dir='work') as tmp:
    d=P(tmp)
    for width,step in [(65,1),(192,64),(384,128),(256,256)]:
        src=P('programs/gzip.rap').read_text().replace('inflate gzip 262144','inflate gzip '+str(width))
        (d/'unit.rap').write_text(src)
        prog=d/'unit'
        check=sp.run(['raptor/raptorc',d/'unit.rap','--pipeline',prog],capture_output=True,check=True)
        assert ('step='+str(step if step>1 else 0)+'\n').encode() in check.stderr
        binary=prog.read_bytes()
        offset=struct.unpack_from('<I',P(io+'gzword.rti').read_bytes(),16)[0]
        assert binary[offset:offset+4]==b'\xf3\x0f\x1e\xfa'
        asm=d/'check.S'
        asm.write_text(f'.text\n.p2align 5\n.globl raptor_inplace\nraptor_inplace:\n.incbin "{prog}",{offset},448\n.section .note.GNU-stack,"",@progbits\n')
        sp.run(['gcc','-O2','labs/stepcheck.c',asm,'-o',d/'check'],check=True)
        sp.run([d/'check',str(step)],check=True)
    # Inspect the packed ELF, independently of any section headers.
    for a in allapps:
        for v in variants(a):
            data=P(exe(a,v)).read_bytes()
            ph=struct.unpack_from('<Q',data,32)[0]
            size,n=struct.unpack_from('<HH',data,54)
            segments=[struct.unpack_from('<II',data,ph+i*size) for i in range(n)]
            assert any(k==0x6474e552 for k,f in segments)
            assert any(k==0x6474e551 and not(f&1) for k,f in segments)
            assert not any(k==1 and f&3==3 for k,f in segments)
        print('PASS',a,'RELRO, non-executable stack and disjoint writable/executable loads')
