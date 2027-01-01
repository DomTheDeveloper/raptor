"""Compile the original Optimal frontier into a bounded index. Hashes are only filters."""
from pathlib import Path
root=Path(__file__).resolve().parent
codes=(root/'programs.txt').read_text().splitlines()
full=list(map(int,(root/'probes.txt').read_text().split()))
assert len(codes)==9104

def step(k,a,b):
 return (min(a,b),max(a,b),(a+b+1)//2,min(a+b,255),max(0,a-b),a&b,a|b,a^b,(a+b)%256,(a-b)%256)[k]
def evalcode(p,x):
 r=[x//256,x%256]
 if len(p)==1:return r[int(p)]
 for t in range(0,len(p),3):
  k,i,j=map(int,p[t:t+3]);r.append(step(k,r[i],r[j]))
 return r[-1]
def point(p,S):return bytes(evalcode(p,x) for x in S)

def code(s):
 if len(s)==1:return int(s)
 z=0
 for j in range(0,len(s),3):
    k,a,b=map(int,s[j:j+3])
    assert 0<=a<2+j//3 and 0<=b<2+j//3
    z|=((k+1)*16+a*4+b)<<(8*(j//3))
 return z
def key(s):
 x=2166136261
 for b in point(s,full):x=(x^b)*16777619&0xffffffff
 return (x<<32)|code(s)
rows=sorted(map(key,codes))
assert len(set(rows))==9104
dest=Path(__file__).resolve().parents[1]/'raptor/verified/optimal_index.h'
dest.write_text('// Generated from Optimal. Every lookup requires exhaustive verification.\nstatic constexpr unsigned probes[]={'+','.join(map(str,full))+'};\nstatic constexpr unsigned long index_rows[]={\n'+''.join('0x%xUL,\n'%r for r in rows)+'};\n')
