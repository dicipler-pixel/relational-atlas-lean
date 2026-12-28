"""Independent assembly check from interlacement. Run from the integrated directory."""
from itertools import combinations
from collections import Counter
import csv,json
from pathlib import Path
from math import isqrt

def records(w):
    n=max(map(abs,w))+1
    visits=[[] for _ in w]
    v=0; time=0; seen=set()
    while v not in seen:
        seen.add(v)
        for i,a in enumerate(w):
            lower=abs(a)-1
            if v==lower or v==lower+1:
                visits[i].append(time)
                time+=1
                v=2*lower+1-v
    assert v==0 and len(seen)==n and time==2*len(w)
    return [sum(1<<i for i,(p,q) in enumerate(visits) if (a<p<b)^(a<q<b) if i!=j)
            for j,(a,b) in enumerate(visits)]
    
def diagonal(rows,x):
    piv={}
    for i,a in enumerate(rows):
        b=a^(x&(1<<i))
        while b:
            k=b.bit_length()
            if k not in piv:
                piv[k]=b
                break
            b^=piv[k]
        else:return 0
    return 1

def bracket(w,A):
    n=len(w); N=1<<n
    z=[diagonal(A,x) for x in range(N)]
    y=[0]*N
    for i in range(n):
        h=1<<i
        for l in range(0,N,2*h):
            for j in range(l,l+h):
                k=j+h
                z[j],y[j],z[k],y[k]=z[j]-y[k],y[j]+z[k],z[k]-y[j],y[k]+z[j]
    x=sum(1<<i for i,t in enumerate(w) if t<0)
    ans=[]
    for mask in range(N):
        k=mask^x
        square=y[k]**2+z[k]**2
        g=isqrt(square)
        assert g*g==square and g%2
        ans.append(g)
    return ans

def code(v):
    return ((v*v-1)//(-8))%4

def audit(w):
    m=len(w); A=records(w)
    assert not any(a.bit_count()%2 for a in A)
    signs=[1 if v>0 else -1 for v in w]
    T=bracket(w,A)
    C=[code(v) for v in T]
    d=[(C[1<<i]-C[0])%4 for i in range(m)]
    c=[[int(a>>j&1)*signs[i]*signs[j] for j in range(m)] for i,a in enumerate(A)]
    # Test every switch, one root-independent recurrence, and every omitted site.
    for mask in range(1,len(T)):
        i=mask.bit_length()-1; z=mask^(1<<i)
        assert T[mask]==T[~mask]
        assert (C[z]+d[i]-sum(v for j,v in enumerate(c[i]) if z>>j&1))%4==C[mask]
    for r in range(m):
        for i in range(m):
            if r==i: continue
            recovered=2*d[i]-sum(C[1<<i]+C[1<<j]-C[0]-C[(1<<i)+(1<<j)] for j in range(m) if j!=r and j!=i)
            assert recovered%4==c[i][r]%4
    for i,j in combinations(range(m),2):
        a,b=1<<i,1<<j
        persistent=all(c[i][k]==c[j][k] for k in range(m) if k not in (i,j))
        depth=min((mask.bit_count() for mask in range(len(T)) if not(mask&(a+b)) and T[mask+a]!=T[mask+b]),default='tied')
        assert persistent==(depth=='tied')
        assert depth in [0,1,'tied']
        yield (i+1,j+1),(T[0],T[a],T[b],str(depth),len(T)//4)

folder=Path('../geometry')
db=json.loads((folder/'braids.json').read_text())
with (folder/'fox.csv').open() as f:
    ref={(r['word'],int(r['i']),int(r['j'])):(int(r['base']),int(r['left']),int(r['right']),r['depth'],int(r['common_contexts'])) for r in csv.DictReader(f)}
cnt=Counter()
for name,w in db.items():
    cnt['words']+=1;cnt['full starts']+=1<<len(w)
    for (i,j),data in audit(w):
        assert data==ref.pop((name,i,j))
        cnt['pairs']+=1
        cnt['paired contexts']+=data[-1]
        cnt['depth '+data[-2]]+=1
        if data[-2]=='tied':cnt['persistent contexts']+=data[-1]
assert not ref
print("From the braid list, exact binary interlacement and Gaussian-integer tensor product")
print(cnt)
print("Every magnitude was an odd integer. Every start passed the mirror and code recurrence checks.")
print("Every omitted-site signed row was correctly recovered. All signed twin tests matched persistence.")
print("All 12,371 sets of output fields matched the archived Fox calculations.")

