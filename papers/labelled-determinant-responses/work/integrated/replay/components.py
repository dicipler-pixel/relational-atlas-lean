"""Direct cut tests and every distinct subset measurement family for at most four copies."""
from collections import Counter
from itertools import combinations,product
def rank(rows):
    basis={}
    for row in rows:
        while row:
            i=row.bit_length()
            if i not in basis:
                basis[i]=row
                break
            row^=basis[i]
    return len(basis)
def trial():
    adj=[63^(3<<(2*(i//2))) for i in range(6)]
    assert rank(adj)==2
    changes=[]
    for v in range(32): # fix site 5 to zero in every orbit under complementation
        if any((v&nr).bit_count()%2 for nr in adj):continue
        cut=sum((adj[i]&~v).bit_count() for i in range(6) if v>>i&1)
        assert cut%2==0
        changes.append(cut//2%2)
    assert Counter(changes)=={0:4,1:4}
    total=0
    for n in range(1,5):
        q=Counter(sum(b<<i for i,b in enumerate(bits)) for bits in product(changes,repeat=n))
        pool=(1<<n)-1
        def counts(rows):
            f=Counter()
            for x,k in q.items():
                f[tuple((x&r).bit_count()%2 for r in rows)]+=k
            return f
        trace=[]
        for k in range(n+1):
            measurements=[pool]+[1<<j for j in range(k)]
            trace.append(counts(measurements)[(0,)*(1+k)])
        print('copies',n,'pooled then successive baselines',trace)
        assert trace==[2**(3*n-1-min(k,n-1)) for k in range(n+1)]
        # Include the pooled row. Repeated or empty rows do not change a partition.
        for length in range(pool):
            for sub in combinations(range(1,pool),length):
                M=(pool,)+sub
                u=rank(M)
                c=counts(M)
                assert len(c)==1<<u and set(c.values())=={1<<(3*n-u)}
                total+=1
    print('all families and all attainable outputs',total)
    assert total==1+4+64+16384
if __name__=='__main__':trial()
