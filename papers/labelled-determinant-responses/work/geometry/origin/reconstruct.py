"""Check Sidon Face Lab's archived coordinates against the gap-wall construction."""
import numpy as np
from itertools import combinations
from collections import Counter
from math import gcd
import json,sys
from pathlib import Path
source=Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/"nest"/"shape.raw")
mesh=json.JSONDecoder().raw_decode(source.read_text().split('const adaptive=')[1])[0]
V=np.array(mesh['vertices']);F=mesh['faces']
HH=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
assert np.array_equal(HH.T@HH,np.eye(3,dtype=int)*4)
I=np.array([[int(i<=k<j) for k in range(4)] for i,j in combinations(range(5),2)])
def rep(u):
    return tuple(map(int,u*np.sign(next(c for c in u if c))/gcd(*u)))
raw=[a-b for a,b in combinations(I,2) if min(a-b)<0<max(a-b)]
W=np.array(sorted(set(rep(q) for q in raw)))
print("Nonnested pairs",len(raw),"distinct wall equations",len(W))
W=np.vstack([W,np.eye(4,dtype=int)])
axes={}
for w in W:axes.setdefault(rep(w@HH),[]).append(w.tolist())
print("Axes",len(axes), "parallel pairs",[(ax,q) for ax,q in axes.items() if len(q)>1])
A=np.array(list(axes));A=A/np.linalg.norm(A,axis=1)[:,None];N=np.vstack([A,-A])
mapping=[]
for face in F:
    pts=V[face];n=np.argmax(np.min(N@pts.T,axis=1))
    assert np.max(np.abs(pts@N[n]-1)) < 1e-8
    mapping.append(n)
assert len(set(mapping))==len(N)==len(F) and (N@V.T).max()<=1+1e-8
print('Vertices, edges, face sizes',len(V),sum(map(len,F))//2,Counter(map(len,F)))
new={}
for idx in combinations(range(len(N)),3):
    a=N[list(idx)]
    if abs(np.linalg.det(a))<1e-12: continue
    p=np.linalg.solve(a,np.ones(3))
    if (N@p).max()>1+1e-9:continue
    ds=np.linalg.norm(V-p,axis=1)
    assert ds.min()<1e-8
    new[int(ds.argmin())]=float(ds.min())
print("Triple intersections recovered",len(new),"max Euclidean vertex error",max(new.values()))
assert len(new)==len(V)
R=np.array([(0,a,b,c,D) for D in range(11,31) for a,b,c in combinations(range(1,D),3)])
G=np.diff(R,axis=1)
keep=np.all(np.diff(np.sort(G@I.T,axis=1),axis=1)>0,axis=1)
G=G[keep]
print('Five-mark Sidon rulers 11..30',len(G))
nw=W@HH/2
scale=np.linalg.norm(nw,axis=1)
true=abs(G@W.T)/scale
est=abs(G@W.T)/np.max(abs(nw@N.T),axis=1)
print('max difference',abs(true.min(1)-est.min(1)).max())
orig=[1,3,5,2]
print('gap example',orig,'distance',true[0].min(),'nearest normals',W[true[0]==true[0].min()].tolist())
assert len(G)==12178 and np.allclose(true.min(1),est.min(1),atol=1e-12,rtol=0)
