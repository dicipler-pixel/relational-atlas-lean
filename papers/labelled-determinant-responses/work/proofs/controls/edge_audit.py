"""Exhaustive off-root edge selection on small complete multipartite graphs.
Diagonal tests use binary elimination. Gaussian sums are exact.
Bits are indexed from the least significant position.
"""
from itertools import combinations
from collections import Counter, defaultdict
import json

def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)

def pack(values):
    return sum(t << i for i,t in enumerate(values))

def run(classes, isolates):
    parts = [i for i,k in enumerate(classes) for _ in range(k)]
    A = [pack(a!=b for b in parts) for a in parts]+[0]*isolates
    n = len(A)
    V,U = range(n),range(1<<n)
    edges = [(i,j) for i,j in combinations(V,2) if A[i]>>j & 1]
    good, complete = [], []
    for d in U:
        M = [a^(d & (1<<i)) for i,a in enumerate(A)]
        if rank(M)==n:
            good.append(d)
        if [pack((a&b).bit_count()%2 for b in M) for a in M]==M:
            complete.append(d)
    D,h = [],[]
    for x in U:
        z = Counter((d^x).bit_count()%4 for d in good)
        a,b = z[0]-z[2],z[1]-z[3]
        assert not a*b
        t = abs(a)+abs(b)
        assert t%2 == 1
        if classes==(2,2,2):
            u,v,w = [1-((x>>i)&3).bit_count() for i in (0,2,4)]
            assert t==abs(1-4*(u*v+v*w+w*u))
        D.append(t)
        h.append((((t if t%4==1 else -t)-1)//4)%4)
    def bit(x,i,j):
        return int((h[x^(1<<i)]+h[x^(1<<j)]-h[x]-h[x^(1<<i)^(1<<j)])%4==3)
    def cut(v):
        return sum((row & ~v).bit_count() for i,row in enumerate(A) if v>>i&1)
    for x in U:
        assert h[x]==h[(len(U)-1)^x]
        for i,j in combinations(V,2):
            mixed = (h[x^(1<<i)]+h[x^(1<<j)]-h[x]-h[x^(1<<i)^(1<<j)])%4
            assert mixed == (((A[i]>>j)&1)*(-1)**(((x>>i)^(x>>j))&1))%4
    R = [x for x in U if all((row&x).bit_count()%2==0 for row in A)]
    P = [x for x in U if all((h[y^x]-h[y])%2==0 for y in U)]
    H = [x for x in U if all(D[y^x]==D[y] for y in U)]
    assert P == [x for x in R if cut(x)%4==0]
    assert H == [x for x in U if all(not bit(x,*e) for e in edges)]
    assert set(H)<=set(P)
    delta = int(len(R)>len(P))
    k = n-rank(A)-rank(H)-delta
    assert len(R)==len(P)<<delta and len(P)==len(H)<<k
    assert 0<=k<=max(n-3,0)
    full = [tuple(D[s^x] for s in U) for x in U]
    tests = []
    for r in V:
        short = [s for s in U if not (s>>r)&1 and s.bit_count()<=2]
        keys = [tuple(h[x^s]%2 for s in short) for x in U]
        fibres = defaultdict(set)
        for x in U:
            fibres[keys[x]].add(full[x])
        assert len(fibres)==len(U)//len(P)
        assert set(map(len,fibres.values())) == {1<<k}
        bad = [x for x in P if x not in H]
        mask = {e:pack(bit(x,*e) for x in bad) for e in edges if r not in e}
        def works(E):
            bits = 0
            for e in E:
                bits |= mask[e]
            return bits == (1<<len(bad))-1
        choices = list(combinations(mask,k))
        # Direct checks over actual pairs of distinct tables with the same
        # short record, independent of the radical-based filter for each list.
        measurements = [pack(bit(x,*e) for e in mask) for x in U]
        conflicts = {measurements[x]^measurements[y] for x,y in combinations(U,2)
                     if keys[x]==keys[y] and full[x]!=full[y]}
        assert 0 not in conflicts
        def brute(E):
            chosen = pack(e in E for e in mask)
            return all(chosen & c for c in conflicts)
        assert all(works(E)==brute(E) for E in choices)
        hits = [E for E in choices if works(E)]
        assert hits
        smaller = sum(works(E) for E in combinations(mask,k-1)) if k else None
        assert not smaller
        decoder = {}
        for x in U:
            key = keys[x]+tuple(bit(x,*e) for e in hits[0])
            assert decoder.setdefault(key,full[x])==full[x]
        tests.append(dict(root=r,records=len(fibres),tables_per_record=1<<k,
                          works=len(hits),tested=len(choices),example=hits[0],
                          shorter_working_sets=smaller, edges=list(mask),
                          works_by_lexicographic_combination="".join(
                              "1" if works(E) else "0" for E in choices)))
    return dict(classes=classes, isolates=isolates, n=n, survivors=len(good),
                completions=len(complete), rank=rank(A), blocks=rank(H),
                delta=delta, old_exponent=k+delta, exponent=k, roots=tests,
                complete_records=len(U)//len(P), complete_tables=len(set(full)))

if __name__=="__main__":
    cases = [((),0),((),1),((2,2),0),((2,2,2),0),((2,2,2),1),
             ((2,2,2),2),((2,2,2,2),0),((2,2,4),0)]
    print(json.dumps([run(*case) for case in cases],indent=2))
