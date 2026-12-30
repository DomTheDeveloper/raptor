"""Load the compiler profiles and adapt the fixed-capacity route example."""
import sys, importlib.util
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT/'reductions'))
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,ROOT/path)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
ledger=load('ledger_front','comparison/code/src/frontend.py')
reducer=load('reducer','reductions/raptor.py')
graph=load('graphs','mazes/src/frontend.py')
PROFILES=('general','ledger','reports','image','graph')
def adapt(src):
    # Restrict the existing synth.py substitution to exactly the documented signature.
    header,body=src.split('\n',1)
    if header!='finite def route(edges: Graph[128, 4], start: int, goal: int) -> Path[128]:' or ': int' in body:
        raise ValueError('Unsupported graph adapter input.')
    text=header.replace(': int',': u8')+'\n'+body
    ir=graph.analyze(text)
    assert (ir['capacity'],ir['degree'])==(128,4)
    return text
