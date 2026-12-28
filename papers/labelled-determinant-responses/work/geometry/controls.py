"""Separate span and ordinary-step controls. No identification of the two."""
import itertools
R=(0,1,4,9,15,22,32,34)
def scan(D):
    count=0
    winners=[]
    for x in itertools.combinations(range(1,D),6):
        count+=1
        v=(0,)+x+(D,)
        d=set()
        for j,z in enumerate(v):
            a={z-u for u in v[:j]}
            if d&a:break
            d.update(a)
        else:
            assert len(d)==28
            winners.append(v)
    return count,winners
assert len({b-a for a,b in itertools.combinations(R,2)})==28
D={b-a for a,b in itertools.combinations(R,2)}
assert set(range(1,16))<=D and 16 not in D
# The lower bound from 28 distinct integer distances excludes spans <= 27.
for n in range(28,35):
    count,sols=scan(n)
    assert sols==([] if n<34 else [R,tuple(34-i for i in R[::-1])])
    print(n,count,sols)
def trace(n,m):
    values=[n]
    word=''
    for _ in range(m):
        word+='O' if n%2 else 'E'
        n=3*n+1 if n%2 else n//2
        values.append(n)
    return word,values
def cutmatch(a,b,cycles):
    assert b in a+a and len(a)==len(b)
    for w in [a,b]:
        p=[0,1,2]
        for c in w:
            i=int(c=='E')
            p[i],p[i+1]=p[i+1],p[i]
        assert sum(i==p[i] for i in range(3))==cycles-1
cutmatch('EEO','EOE',2)
cutmatch('EEEOEO','EOEOEE',1)
for k in range(1,51):
    L=3**k
    assert trace(4*L//3,3)==('EEO',[4*L//3,2*L//3,L//3,L+1])
    assert trace(2*L,3)==('EOE',[2*L,L,3*L+1,(3*L+1)//2])
    if k>1:assert trace(2*L-4,3)==('EOE',[2*L-4,L-2,3*L-5,(3*L-5)//2])
a,b=trace(24,6),trace(22,6)
assert a==('EEEOEO',[24,12,6,3,10,5,16])
assert b==('EOEOEE',[22,11,34,17,52,26,13])
print(a,b,'first down-crossing below 9 only in first. Both leave [9,27).')
