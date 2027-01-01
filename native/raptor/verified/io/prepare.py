"""Build RAPTOR runtime layouts with two fixed, relocation-free regions."""
import hashlib, os, pathlib, subprocess, sys, tempfile, struct
p = pathlib.Path
out = p(sys.argv[1])
name = out.stem
with tempfile.TemporaryDirectory(dir=out.parent) as d:
    body = 'raptor_fold' if name == 'sql' else 'raptor_inplace'
    exe = p(d) / 'layout'
    subprocess.run([sys.argv[2], '-DBODY='+body, '-Wl,--gc-sections,--build-id=none,--rosegment,-z,nosectionheader,-z,pack-relative-relocs',
                    '-s', 'io/'+name+'.o', 'io/slots.S', *sys.argv[3:], '-o', exe], check=True)
    data = exe.read_bytes()
    assert data[:6] == b'\x7fELF\x02\x01'
    def slot(signature, flags):
        at = data.index(signature)
        if data.find(signature, at+1) >= 0:
            raise RuntimeError('ambiguous region')
        offset = struct.unpack_from('<Q',data,32)[0]
        stride,count = struct.unpack_from('<HH',data,54)
        for j in range(count):
            kind,mode,base,va,_,size = struct.unpack_from('<IIQQQQ',data,offset+j*stride)
            if kind == 1 and mode == flags and base <= at and at+len(signature) <= base+size:
                return at
        raise RuntimeError('unexpected section permissions')
    header = struct.pack('<8s8sII',b'RIMAGE02',name.encode(),slot(b'\xcc'*320,5),slot(b'\xa7'*336,4))
    tmp = p(d) / 'runtime'
    tmp.write_bytes(header+data+hashlib.sha256(header+data).digest())
    os.replace(tmp,out)
