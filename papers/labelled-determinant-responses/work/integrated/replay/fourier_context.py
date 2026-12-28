"""Exact Fourier comparison of pairs with independently varying contexts.

Supply the geometry directory (contains braids.json and persistent.csv).
Run with assertions enabled. The output goes to the specified CSV path.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys, csv, json, math
import sympy as s
if not __debug__:
    raise RuntimeError("Use assertions.")
X = s.Symbol('X')

def powers(m,d):
    """Integer coefficients of X^j mod Phi_d in increasing order."""
    a = s.Poly(s.cyclotomic_poly(d,X),X)
    return [tuple(int(s.Poly(X**i,X).rem(a).nth(k)) for k in range(a.degree())) for i in range(m)]

def totals(m,d):
    # All sign strings, with bit j set for a positive coefficient.
    basis = powers(m,d)
    vals = [tuple(-sum(col) for col in zip(*basis))]
    for v in basis:
        vals += [tuple(a+2*b for a,b in zip(t,v)) for t in vals]
    return vals

def divisors(m):
    return [int(i) for i in s.divisors(m) if i>1]

def check_lower(m,d):
    a = [0]*d
    a[0] = 1
    for p in s.factorint(d):
        a = [a[j]-a[(j-d//p)%d] for j in range(d)]
    assert set(a) <= {-1,0,1} and {-1,1} <= set(a) and not sum(a)
    a = a * (m//d)
    for e in divisors(m):
        r = tuple(sum(u*v for u,v in zip(col,a)) for col in zip(*powers(m,e)))
        assert any(r) == (d==e)
    return a

def check_length(m):
    # Test all binary strings for the all-orders certificate.
    coeff = {d:totals(m,d) for d in divisors(m)}
    for d in coeff: check_lower(m,d)
    classes = Counter(zip(*coeff.values()))
    assert sorted(classes.values()) == [1]*((1<<m)-2)+[2]
    assert all(c[0]==c[-1] for c in coeff.values())
    # For each pair partition by opposing signs. Intersect the sets of F1 values.
    data = {}
    for i,j in combinations(range(m),2):
        sides = [{},{}]
        for z,F in enumerate(coeff[m]):
            si,sj = (z>>i)&1,(z>>j)&1
            if si!=sj:
                sides[si][F]=z
                assert F!=coeff[m][z^(1<<i)^(1<<j)]
        common = sorted(set(sides[0]) & set(sides[1]))
        primes = list(s.factorint(m))
        predicted = len(primes)==1 and (j-i)%(m//primes[0])==0
        assert bool(common) != predicted
        # Specific counterexamples at the first missing prime step.
        witnesses = []
        if common:
            p = next(p for p in primes if (j-i)%(m//p))
            masks = [sum(1<<k for k in range(u%(m//p),m,m//p)) for u in [i,j]]
            x,y = masks
            assert x&y==0 and coeff[m][x]==coeff[m][y]
            witnesses = [x,y]
        data[i,j] = (predicted,len(common),witnesses)
    return data

def main(G,out):
    words = json.loads((G/'braids.json').read_text())
    edges = list(csv.DictReader((G/'persistent.csv').open()))
    tested = {m:check_length(m) for m in range(2,15)}
    stat = Counter()
    with out.open('w',newline='') as f:
        a=csv.writer(f,lineterminator='\n')
        a.writerow(['word','i','j','length','robust','common_F1_values','left_context','right_context'])
        for row in edges:
            w=words[row['word']]
            m=len(w)
            i,j=int(row['i'])-1,int(row['j'])-1
            assert w[i]==w[j]
            robust,N,eg = tested[m][i,j]
            stat[m,robust]+=1
            L=R=''
            if eg:
                x,y = eg if w[i]<0 else eg[::-1]
                start = sum((u>0)<<k for k,u in enumerate(w))
                L=x^start^(1<<i)
                R=y^start^(1<<j)
                assert (L|R)&((1<<i)|(1<<j))==0 and L!=R
            a.writerow([row['word'],i+1,j+1,m,int(robust),N,L,R])
    assert sum(stat.values())==1384
    print('m,robust,ambiguous,nonzero_orders')
    for m in tested: print(m,stat[m,True],stat[m,False],len(divisors(m)),sep=',')
    print('robust',sum(stat[m,True] for m in tested),'ambiguous',sum(stat[m,False] for m in tested))
    print('All positive-bit signatures and order witnesses checked through m=14.')

if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
