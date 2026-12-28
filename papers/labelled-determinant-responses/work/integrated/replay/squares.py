"""An independent replay from the archived letters. No floating thresholds."""
import csv,json,itertools,math,collections,sys
from fractions import Fraction as F
from pathlib import Path
here=Path(__file__).resolve().parent
geom=here.parents[1]/"geometry"
def det(A):
    if not A:return 1
    if len(A)==1:return A[0][0]
    return sum((-1)**i*c*det([r[:i]+r[i+1:] for r in A[1:]]) for i,c in enumerate(A[0]) if c)
def value(w,mask):
    n=max(map(abs,w))+1
    cols=[]
    for j in range(n-1):
        col=[int(i==j) for i in range(n)]
        for k,g in enumerate(w):
            i=abs(g)-1
            a,b=col[i:i+2]
            col[i:i+2]=[2*a-b,a] if ((g>0)^bool(mask&(1<<k))) else [b,2*b-a]
        col[j]-=1
        cols.append(col[:-1])
    return abs(det(cols))
def step(x,y):return F(y-x,y+x)
def scale(u,v):return (u+v)/(1+u*v)
def sign(t):return (t>0)-(t<0)
def binom(u):return (sign(u),2*u*u>1)
def prime_factors(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%q for q in range(2,p))]
def ram(n,i):
    # Ramanujan sum via elementary inclusion-exclusion over non-coprime residues.
    p=prime_factors(n)
    return sum((-1)**k*(n//v) for k in range(len(p)+1)
        for z in itertools.combinations(p,k) for v in [math.prod(z)] if i%(n//v)==0)
def norm(u):
    return sum(a*b*ram(len(u),i-j) for i,a in enumerate(u) for j,b in enumerate(u))
def verify():
    catalogue=json.loads((geom/'braids.json').read_text())
    fox={(q['word'],int(q['i'])-1,int(q['j'])-1):q for q in csv.DictReader((geom/'fox.csv').open())}
    singles=collections.Counter()
    squares=collections.Counter()
    interactions=collections.Counter()
    profiles=[set() for _ in range(6)]
    failed=[]
    signs={}
    counts=collections.Counter()
    def q(v):
        return ((v if v%4==1 else -v)-1)//4 %4
    for name,w in catalogue.items():
        m=len(w)
        a=value(w,0)
        B=[value(w,1<<i) for i in range(m)]
        assert all(u>0 and u%2 for u in [a]+B)
        Z=[step(a,b) for b in B]
        singles.update(binom(t) for t in Z)
        for group,profile in zip(profiles,[a,(a,m),(a,tuple(sorted(binom(t) for t in Z))),tuple(sorted(Z)),tuple(sorted(map(abs,Z))),tuple(sorted(B))]):group.add(profile)
        revealed=set()
        C=[[0]*m for _ in range(m)]
        for i,j in itertools.combinations(range(m),2):
            b,c=B[i],B[j]
            row=fox[name,i,j]
            assert [a,b,c]==[int(row[t]) for t in ('base','left','right')]
            d=value(w,(1<<i)|(1<<j))
            h=F(a*d-b*c,a*d+b*c)
            assert scale(-Z[i],step(c,d))==h==scale(-Z[j],step(b,d))
            t=(q(b)+q(c)-q(a)-q(d))%4
            assert t!=2 and t==(q(b*c)-q(a*d))%4
            C[i][j]=C[j][i]=t
            ratio=((1-h)/(1+h))
            x=(ratio.numerator*pow(ratio.denominator,-1,16))%16
            assert q(x)==t
            counts[t]+=1
            signs.setdefault((sign(h),t),(name,i+1,j+1,a,b,c,d,str(h)))
            squares["total"]+=1
            squares["interaction"]+=bool(h)
            squares["strict_reversal"]+=int(Z[i]*step(c,d)<0 or Z[j]*step(b,d)<0)
            squares["change_of_flat"]+=int((a==b and c!=d) or (a==c and b!=d))
            if a==b and c!=d:revealed.add(i)
            if a==c and b!=d:revealed.add(j)
            if (name,i,j) in [('8_20',0,3),('4_1',0,2)]:print(name,i+1,j+1,a,b,c,d,h)
            if row['depth']=='tied': interactions['tied with nonzero H' if h else 'tied with zero H']+=1
        for i in range(m):
            for r in range(m):
                if i!=r:
                    assert C[i][r]==(2*(q(B[i])-q(a))-sum(C[i][j] for j in range(m) if j!=r))%4
                    counts["oriented recoveries"]+=1
        for i,j in itertools.combinations(range(m),2):
            agree=all(C[i][h]==C[j][h] for h in range(m) if h not in (i,j))
            assert agree==(fox[name,i,j]['depth']=='tied'),(name,i,j)
            counts['predicted']+=int(agree)
        assert all(v or i in revealed for i,v in enumerate(Z))
        for i in range(m-2):
            x,y,z=w[i:i+3]
            if x==z and x*y>0 and abs(x-y)==1:
                r=w[:i]+[y,x,y]+w[i+3:]
                assert value(r,0)==a
                if sorted(B)!=sorted(value(r,1<<j) for j in range(m)):failed.append([name,i+1])
    print("short record",counts,signs)
    print("signed bins",sorted(singles.items()))
    print("profiles",list(map(len,profiles)))
    print("squares",dict(squares))
    print("intersections",dict(interactions))
    print("changed profiles under braid moves",failed)
    assert len(fox)==squares['total']==12371 and len(failed)==12
    assert [len(g) for g in profiles]==[57,177,237,249,249,249]
    assert (squares['interaction'],squares['strict_reversal'],squares['change_of_flat'])==(12193,3523,225)
    # Pair identifiability from the order-m frequency by the prime-power test.
    # Check every ambiguity witness by summing its squared magnitude across
    # primitive conjugates. This uses integer Ramanujan sums and no division by Phi.
    hist=collections.Counter()
    seen=set()
    for q in csv.DictReader((here/'fourier_context.csv').open()):
        w=catalogue[q['word']]
        n=len(w)
        i,j=int(q['i'])-1,int(q['j'])-1
        key=q['word'],i,j
        assert fox[key]['depth']=='tied' and w[i]==w[j] and key not in seen
        seen.add(key)
        p=prime_factors(n)
        robust=len(p)==1 and (j-i)%(n//p[0])==0
        assert robust==bool(int(q['robust']))
        hist[n,robust]+=1
        if robust:continue
        s,t=int(q['left_context']),int(q['right_context'])
        assert not ((s|t)&((1<<i)|(1<<j))) and 0<=s<1<<n and 0<=t<1<<n
        def pat(mask):return [sign(a)*(-1 if mask>>k&1 else 1) for k,a in enumerate(w)]
        u,v=pat(s|1<<i),pat(t|1<<j)
        assert u!=v and norm([a-b for a,b in zip(u,v)])==0,(q,u,v)
        if key==('5_2',0,1):print("5_2 collision",u,v)
    assert seen=={k for k,t in fox.items() if t['depth']=='tied'}
    print("m,forced,ambiguous",[(m,hist[m,True],hist[m,False]) for m in sorted({m for m,_ in hist})])
    assert sum(v for (m,b),v in hist.items() if b)==539
    print('PASS all independent row checks')
if __name__=='__main__':verify()
