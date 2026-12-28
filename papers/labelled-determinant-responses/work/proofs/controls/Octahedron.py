"""Independent finite check of the literal bracket, mirror and every mixed law."""
from itertools import product, combinations
from math import isqrt
from collections import Counter
import json
V=range(6)
bits=list(product(range(2),repeat=6))
A=[[int(i//2!=j//2) for j in V] for i in V]
def kernel(d,v):
    return all((sum(u*w for u,w in zip(row,v))+d[i]*v[i])%2==0 for i,row in enumerate(A))
def completion(p):
    return all((sum(A[i][k]*A[k][j] for k in V)+A[i][j]*(1+p[i]+p[j]))%2==0 for i in V for j in V)
def add(a,b):return tuple(x^y for x,y in zip(a,b))
def flip(x,i):return tuple(x[j]^(j==i) for j in V)
def code(d):return ((d-1)//4 if d%4==1 else -((d+1)//4))%4
reg=[d for d in bits if not any(kernel(d,v) for v in bits[1:])]
assert not any(map(completion,bits))
D={}
for x in bits:
    e={d:sum(add(d,x)) for d in reg}
    sq=sum((1,0,-1,0)[(e[d]-e[f])%4] for d in reg for f in reg)
    t=isqrt(sq)
    assert t*t==sq
    D[x]=t
h={x:code(D[x]) for x in bits}
pairs=mirrors=0
for x,s in product(bits,repeat=2):
    u=add(x,s)
    assert h[u]==h[add(u,bits[-1])]
    mirrors+=1
    for i,j in combinations(V,2):
        if s[i] or s[j]:continue
        assert (h[flip(u,i)]+h[flip(u,j)]-h[u]-h[flip(flip(u,i),j)]-A[i][j]*(1-2*(x[i]^x[j])))%4==0
        pairs+=1
T={x:tuple(D[add(x,s)] for s in bits) for x in bits}
out={}
for r in V:
    fibres={}
    for x in bits:
        short=tuple(h[add(x,s)]%2 for s in bits if not s[r] and sum(s)<=2)
        fibres.setdefault(short,set()).add(T[x])
    out[r]=dict(Counter(map(len,fibres.values())))
print(json.dumps(dict(A=A,regular=reg,magnitudes=list(D.values()),counts=sorted(Counter(D.values()).items()),mirror=mirrors,unordered_mixed=pairs,completions=0,short_fibres=out),indent=1))
