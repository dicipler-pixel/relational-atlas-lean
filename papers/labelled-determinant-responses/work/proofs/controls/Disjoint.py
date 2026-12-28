"""Stress-test the corrected exponent against cancellation across two components.
Build the full 4096 by 4096 table of magnitudes directly from regular states
and compare entire rows exactly. No hash or rank surrogate is used for equality.
"""
from collections import Counter, defaultdict
from itertools import combinations
import json

def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j in pivots:
                row ^= pivots[j]
            else:
                pivots[j] = row
                break
    return len(pivots)

def code(d):
    assert d%2 == 1
    a = d if d%4==1 else -d
    return ((a-1)//4)%4

def experiment(copies):
    n = 6*copies
    N = 1<<n
    V = range(n)
    X = range(N)
    A = [sum(1<<j for j in V if i//6==j//6 and i//2!=j//2) for i in V]
    edges = [(i,j) for i,j in combinations(V,2) if (A[i]>>j)&1]
    reg = [d for d in X if rank([a|(d&1<<i) for i,a in enumerate(A)])==n]
    assert len(reg)==13**copies
    D = []
    for x in X:
        re = im = 0
        for d in reg:
            p = (x^d).bit_count()%4
            re += (1,0,-1,0)[p]
            im += (0,1,0,-1)[p]
        assert re==0 or im==0
        D.append(abs(re)+abs(im))
    H = [code(t) for t in D]
    for x in X:
        assert H[x]==H[(N-1)^x]
        for i,j in combinations(V,2):
            u,v = x^(1<<i),x^(1<<j)
            expected = ((A[i]>>j)&1)*(-1)**(((x>>i)^(x>>j))&1)
            assert (H[u]+H[v]-H[x]-H[u^(1<<j)]-expected)%4==0
    B = [t%2 for t in H]
    rows = [bytes(D[s^x] for s in X) for x in X]
    low_rows = [bytes(B[s^x] for s in X) for x in X]
    K = [x for x in X if all((x&a).bit_count()%2==0 for a in A)]
    P = [x for x in K if B[x]==B[0]]
    assert P == [x for x in X if low_rows[x]==low_rows[0]]
    assert len(P)*2==len(K)
    def edge(x,ij):
        i,j=ij
        t=(H[x^(1<<i)]+H[x^(1<<j)]-H[x]-H[x^(1<<i)^(1<<j)])%4
        assert t in (1,3)
        return int(t==3)
    need=n-rank(A)-copies-1
    info = []
    for root in V:
        tests = [s for s in X if not ((s>>root)&1) and s.bit_count()<=2]
        # Select one fixed list using only the period space.
        selected = []
        remaining=P[:]
        for ij in edges:
            if root in ij: continue
            shrunk=[x for x in remaining if edge(x,ij)==0]
            if len(shrunk)<len(remaining):
                selected.append(ij)
                remaining=shrunk
        assert len(selected)==need
        assert len(remaining)==1<<copies
        fibres=defaultdict(dict)
        for x in X:
            rec = bytes(B[x^s] for s in tests)
            supp=bytes(edge(x,e) for e in selected)
            # Equal observables must force equality at all 2^n switches.
            assert fibres[rec].setdefault(supp,rows[x])==rows[x]
        assert all(len(set(f.values()))==(1<<need) for f in fibres.values())
        assert len(fibres)==len(set(low_rows))
        info.append([root,len(fibres),selected])
    G = [0b010101<<(6*i) for i in range(copies)]
    assert all(g in K and g not in P for g in G)
    if copies==2:
        z=G[0]^G[1]
        assert low_rows[z]==low_rows[0] and rows[z]!=rows[0]
        witness = [(v,D[v],H[v],B[v]) for v in [0,*G,z]]
    else:
        witness = []
    return dict(copies=copies,starts=N,regular=len(reg),rank=rank(A),blocks=copies,
                radical_size=len(K),period_size=len(P),full_tables=len(set(rows)),
                low_records=len(set(low_rows)),tables_per_record=1<<need,
                supplement_length=need,root_records_edges=info,
                shift_magnitude_code_bit=witness)

if __name__=='__main__':
    single,double = experiment(1),experiment(2)
    assert double['tables_per_record'] == 2*single['tables_per_record']**2
    print(json.dumps([single,double],separators=(',',':')))

