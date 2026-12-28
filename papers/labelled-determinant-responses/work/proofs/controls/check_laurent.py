"""Independent controls for the Laurent comparison, using the q=1,2,3 words.

The row operator is x -> T*x[left] + (1-T)*x[upper] - x[right].
A pinned solution satisfies all rows except r iff it satisfies every row.
A violation of exactly one row detects precisely a failure for some r.
We test all assignments after pinning c. The shear on F3^2 tests a module
where T acts nontrivially but is not scalar. The nonunit case and changing a
single row orientation are intentionally invalid inputs. Keep every hit in an
optional JSON-lines file. This finite test makes no homological claim.
"""
import argparse
from collections import Counter
from itertools import product, permutations
import json

def crossings(q, v):
    n = q + 2
    word = list(range(n)) + ([0,1] if q%2 else [1,0]) + list(range(n-1,1,-1))
    pairs = [[j for j,y in enumerate(word) if y==i] for i in range(n)]
    turn = [int(q%2==0), q%2]+[i%2 for i in range(q)]
    under = [pair[s] for pair,s in zip(pairs,v)]
    over = [pair[1-s] for pair,s in zip(pairs,v)]
    def before(time):
        chosen = max(range(n), key=lambda i: (under[i]-time)%(2*n))
        # Check the strict predecessor against Knot.Wir.Previous independently.
        earlier = [j for j in under if j < time]
        if under[chosen] != max(earlier or under):
            raise ValueError(('predecessor',q,v,time,under,chosen))
        return chosen
    rows = []
    for i in range(n):
        lower = before(under[i]),i
        l,r = lower if turn[i]^v[i] else lower[::-1]
        rows.append((l,before(over[i]),r))
    return rows

def minor(rows,r,c):
    # A row is the pair of its constant and linear coefficients.
    idx = [i for i in range(len(rows)) if i!=r]
    cols = [r if j==c else j for j in idx]
    assert sorted(cols)==[i for i in range(len(rows)) if i!=c]
    poly = [0]*(len(idx)+1)
    for p in permutations(range(len(idx))):
        parity = sum(i>j for k,i in enumerate(p) for j in p[k+1:])
        co = [(-1)**parity]
        for i,k in zip(idx,p):
            j = cols[k]
            l,u,b = rows[i]
            a,t = (u==j)-(b==j), (l==j)-(u==j)
            co = [a*x+t*y for x,y in zip(co+[0],[0]+co)]
        poly = [x+y for x,y in zip(poly,co)]
    return poly

def normal(f):
    g = list(f)
    while g and g[0]==0: g.pop(0)
    while g and g[-1]==0: g.pop()
    return tuple(-a for a in g) if g and g[0]<0 else tuple(g)

def scalar(n,t):
    return [[[((t*i+(1-t)*j-k)%n)==0 for k in range(n)] for j in range(n)] for i in range(n)]

def shear():
    # T(a,b)=(a+b,b). Use the encoding 3*a+b.
    def ok(i,j,k):
        a,b = divmod(i,3)
        c,d = divmod(j,3)
        e,f = divmod(k,3)
        return (a+b-d-e)%3==0 and b==f
    return [[[ok(i,j,k) for k in range(9)] for j in range(9)] for i in range(9)]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--misses')
    args = parser.parse_args()
    hits = open(args.misses, 'w') if args.misses else None
    stats, first = Counter(), {}
    def record(kind,data):
        stats[kind]+=1
        first.setdefault(kind,data)
        if hits: print(json.dumps([kind,data],separators=(',',':')),file=hits)
    tests = [('unit4',scalar(4,3)),('unit5',scalar(5,2)),('shear',shear()),
             ('nonunit',scalar(4,2)),('wrongrow',scalar(5,2))]
    assert minor([(0,0,0)],0,0)==[1]
    stats['one_site_minor_one']=1
    for q in range(1,4):
        n=q+2
        for v in product(range(2),repeat=n):
            rows=crossings(q,v)
            ref=normal(minor(rows,0,0))
            stats['overpasses']+=1
            if q==1:
                stats['q1_det_minus1_abs_'+str(abs(sum(a*(-1)**k for k,a in enumerate(ref))))]+=1
            for c in range(n):
                for r in range(n):
                    poly=minor(rows,r,c)
                    stats['minors']+=1
                    if abs(sum(poly))!=1 or normal(poly)!=ref:
                        record('valid_minor_miss',(q,v,r,c,poly,ref))
                for tag,test in tests:
                    a = rows[:]
                    if tag=='wrongrow':
                        l,u,b=a[0]
                        a[0]=(b,u,l)
                    for inp in product(range(len(test)),repeat=n-1):
                        x=inp[:c]+(0,)+inp[c:]
                        stats[tag+'_assignments']+=1
                        bad=None
                        for j,(l,u,b) in enumerate(a):
                            if not test[x[l]][x[u]][x[b]]:
                                if bad is not None: break
                                bad=j
                        else:
                            if bad is not None:
                                record(tag+'_miss',(q,v,bad,c,x))
    if hits: hits.close()
    for name in ['unit4','unit5','shear','valid_minor']:
        stats[name+'_miss'] += 0
    print(json.dumps(dict(stats=stats,first=first),indent=2,sort_keys=True))
    assert stats['minors']==1128 and stats['overpasses']==56
    assert all(stats[t+'_miss']==0 for t in ['unit4','unit5','shear','valid_minor'])
    assert stats['nonunit_miss'] and stats['wrongrow_miss']
    assert stats['q1_det_minus1_abs_3']==2 and stats['q1_det_minus1_abs_1']==6

if __name__=='__main__': main()
