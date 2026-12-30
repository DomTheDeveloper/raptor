#!/usr/bin/env python3
"""Compare observed stack writes with the independent linked bounds."""
import csv
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
from audit import audit,check

HERE=Path(__file__).resolve().parent


def section(path,name):
    desc=subprocess.check_output(['objdump','-h',path],text=True)
    line,=[s for s in desc.splitlines() if re.match(r'^\s*\d+\s+'+re.escape(name)+r'\s',s)]
    length,address,_,off=map(lambda x:int(x,16),line.split()[2:6])
    return address,path.read_bytes()[off:off+length]


def instrument(temp,original,layout):
    src=temp/'src'
    args=['bash',src/'link.sh',temp/'instrumented',layout]
    if layout=='external':
        args.append(original.with_suffix('.o'))
    subprocess.run(args,check=True)
    test=temp/'instrumented'
    for file in (original,test):
        symbols=subprocess.check_output(['nm','-S',file],text=True)
        _,count,_,_=next(s.split() for s in symbols.splitlines() if s.endswith(' _start'))
        check(int(count,16)==19,'expected a 19-byte entry stub')
    pc,data=section(original,'.text')
    other,code=section(test,'.text')
    check(pc==other and data[19:]==code[19:],'replay does not match the original driver and kernel')
    check(section(original,'.rodata')==section(test,'.rodata'),'changed linked constants')
    return test


def measure(build,inputs,dest,implementations):
    with TemporaryDirectory() as d:
        tmp=Path(d)
        src=tmp/'src'
        shutil.copytree(HERE.parent/'src',src)
        shutil.copyfile(HERE.parent/'abi.h',tmp/'abi.h')
        shutil.copyfile(HERE/'measure.s',src/'start.s')
        link=src/'link.sh'
        script=link.read_text().replace('ld -static ','ld --section-start=.meter=0x800000 -static ')
        link.write_text(script)
        rows=[]
        for name in implementations:
            binary=(build/name).resolve()
            info=audit(binary)
            layout={'Raptor':'compact','Matched':'matched'}.get(name,'external')
            probe=instrument(tmp,binary,layout)
            for case in sorted(inputs.glob('*.csv')):
                data=case.read_bytes()
                count=data.count(b'\n')+int(bool(data) and not data.endswith(b'\n'))
                levels=(max(count,1)-1).bit_length()
                bound=info['baseBytes']+levels*info['perLevelBytes']
                check(bound<16384,'stack exceeds marker window')
                result=subprocess.run([probe,case],check=True,capture_output=True)
                check(result.stdout==subprocess.check_output([binary,case]),'result mismatch')
                check(len(result.stderr)==8,'bad probe response')
                observed=int.from_bytes(result.stderr,'little')
                check(8<=observed<=bound,'unexpected stack high-water mark')
                rows.append([case.stem,name,count,observed,bound,info['executableSHA256']])
            print(f'PASS {name} identical code after _start and all observed stack writes within bound')
    check(rows,'no measured inputs')
    with dest.open('w',newline='') as stream:
        w=csv.writer(stream,lineterminator='\n')
        w.writerow(['case','implementation','rows','deepest_changed_8byte_slot','certified_stack_bound','original_sha256'])
        w.writerows(rows)


if __name__=='__main__':
    if len(sys.argv)<5:
        sys.exit('Usage: python3 stack/observe.py BUILD_DIR INPUT_DIR OUT.csv EXECUTABLE_NAMES...')
    measure(Path(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4:])
