#!/usr/bin/env python3
"""Check an actual source and an extracted native section in two proof kernels."""
from pathlib import Path
import os, sys, tempfile, shutil, subprocess
root=Path(__file__).resolve().parents[1]
def check(src,code):
    if not src or not code or len(src)>260 or len(code)!=9:
        raise ValueError('Expected a canonical source file and a nine-byte section')
    if any((x<32 and x!=10) or x>126 or x in [34,92] for x in src):
        raise ValueError('Use the canonical ASCII grammar, including the final LF')
    env=os.environ.copy()
    env.setdefault("OCAMLRUNPARAM","s=128k,o=20,O=100,i=1")
    if (coq:=env.get("COQ_ROOT")):
        ocaml=str(Path(coq)/'usr/lib/x86_64-linux-gnu/ocaml/5.3.0')
        env.update(PATH=coq+'/usr/bin:'+env['PATH'],OCAMLPATH=ocaml,
                   OCAMLFIND_CONF=coq+'/ocamlfind.conf',COQLIB=ocaml+'/coq',COQCORELIB=ocaml+'/coq-core')
    def vs(xs):return '['+';'.join(map(str,xs))+']'
    with tempfile.TemporaryDirectory() as tmp:
        def call(args):
            r=subprocess.run(args,cwd=tmp,env=env,capture_output=True,text=True,timeout=180)
            if r.returncode:raise RuntimeError(args[0]+' rejected this proof. '+(r.stderr+r.stdout)[-800:])
        work=Path(tmp)
        env['LEAN_PATH']=str(work)
        for ext in ('v','lean'):
            shutil.copyfile(root/'proof'/('Kernel.'+ext),work/('Kernel.'+ext))
        source=src.decode('ascii').replace('\n','\\n')
        (work/'Receipt.lean').write_text('import Kernel\nset_option maxRecDepth 8000\nset_option maxHeartbeats 5000000\n'+
           f'theorem source_and_bytes : Kernel.verify "{source}" {list(code)} = true := by decide +kernel\n#print axioms source_and_bytes\n'+
           f'theorem linked_execution (s : Kernel.Cpu) (dest : Kernel.Word) (ready : Kernel.Ready s dest) : Kernel.Correct "{source}" {list(code)} s dest := Kernel.checked_execution _ _ s dest source_and_bytes ready\n#print axioms linked_execution\n')
        (work/'Receipt.v').write_text('From Coq Require Import List. Import ListNotations. Require Import Kernel.\n'+
           f'Example source_and_bytes : verify {vs(src)} {vs(code)} = true. Proof. vm_compute. reflexivity. Qed.\nPrint Assumptions source_and_bytes.\n'+
           f'Definition linked_execution base x sp old ret mem := end_to_end {vs(src)} {vs(code)} base x sp old ret mem source_and_bytes.\nPrint Assumptions linked_execution.\n')
        call(['lean','-j1','-DElab.async=false','--trust=0','-o','Kernel.olean','Kernel.lean'])
        call(['lean','-j1','-DElab.async=false','--trust=0','Receipt.lean'])
        call(['coqc','-q','Kernel.v'])
        call(['coqc','-q','Receipt.v'])
        print('PASS Lean and Coq reduced the exact source and linked section to true.')
if __name__=='__main__':
    check(Path(sys.argv[1]).read_bytes(),Path(sys.argv[2]).read_bytes())
