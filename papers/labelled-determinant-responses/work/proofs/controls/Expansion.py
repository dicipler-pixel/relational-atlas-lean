"""Independent numerical controls for the even vertex expansion argument.
Run with plain Python 3. Integer arithmetic only. Rows use little-endian masks.
"""
from itertools import combinations, product
from math import prod
from collections import Counter
import json

def rank(rows):
    basis = {}
    for col in rows:
        while col:
            i = col.bit_length()
            if i in basis:
                col ^= basis[i]
            else:
                basis[i] = col
                break
    return len(basis)

def check(parts, edges):
    groups = [j for j,m in enumerate(parts) for _ in range(m)]
    k,n = len(parts),len(groups)
    F = range(1<<n)
    masks = [sum(1<<i for i,j in enumerate(groups) if j==l) for l in range(k)]
    B = [sum(1<<j for j in range(k) if tuple(sorted((i,j))) in edges) for i in range(k)]
    A = [sum(masks[j] for j in range(k) if b>>j&1) for i in groups for b in [B[i]]]
    r = rank(A)
    assert r == rank(B)
    assert all((a&b).bit_count()%2==0 for a in A for b in A)
    ds = []
    completion = 0
    for d in F:
        rows = [a|(d&(1<<i)) for i,a in enumerate(A)]
        if rank(rows)==n: ds.append(d)
        if all((a&b).bit_count()%2==a>>j&1 for a in rows for j,b in enumerate(rows)):
            completion += 1
    assert bool(completion)==any(all(c>>i&1 != c>>j&1 for i,j in edges) for c in range(1<<k))
    subsets = []
    for s in range(1<<k):
        if rank([b&s for i,b in enumerate(B) if s>>i&1])==s.bit_count():
            subsets.append([j for j in range(k) if s>>j&1])
    assert len(ds)==sum(prod(parts[j] for j in J) for J in subsets)
    h,mag=[],[]
    for x in F:
        re = im = 0
        for d in ds:
            w = (x^d).bit_count()%4
            re += (1,0,-1,0)[w]
            im += (0,1,0,-1)[w]
        z = [m//2-(mask&x).bit_count() for m,mask in zip(parts,masks)]
        L = sum((-4)**(len(J)//2)*prod(z[j] for j in J) for J in subsets)
        phase = (n-x.bit_count())%4
        assert (re,im)==(L*(1,0,-1,0)[phase],L*(0,1,0,-1)[phase])
        assert L%4==1
        h.append(((L-1)//4)%4)
        mag.append(abs(L))
        assert h[x]==(-sum(z[i]*z[j] for i,j in edges))%4
        if all((a&x).bit_count()%2==0 for a in A):
            s = [(x&m).bit_count()%2 for m in masks]
            assert (h[x]-h[0])%2==sum(s[i]*s[j] for i,j in edges)%2
    for x in F:
        assert h[x]==h[x^((1<<n)-1)]
        for i,j in combinations(range(n),2):
            a,b=x^(1<<i),x^(1<<j)
            weight=(A[i]>>j&1)*(-1)**((x>>i&1)+(x>>j&1))
            assert (h[a]+h[b]-h[x]-h[a^(1<<j)]-weight)%4==0
    return bool(completion),mag

def main():
    counts = Counter()
    cases = [(2,)*k for k in range(1,5)] + [(2,2,4),(2,4,2),(4,2,2),(4,4),(2,4,6)]
    for parts in cases:
        E = list(combinations(range(len(parts)),2))
        for bits in product(range(2),repeat=len(E)):
            edges = {e for e,t in zip(E,bits) if t}
            completion,mag = check(parts,edges)
            counts['systems']+=1
            counts['starts']+=len(mag)
            counts['noncompletable']+=not completion
            if len(parts)==4 and len(edges)==6:
                counts['K4_doubled_baseline'] = mag[0]
                counts['K4_wrong_without_quartic'] = abs(1-4*len(edges))
                assert mag[0]==7 and mag[0]!=counts['K4_wrong_without_quartic']
    print(json.dumps(counts,indent=2,sort_keys=True))

if __name__=='__main__': main()
