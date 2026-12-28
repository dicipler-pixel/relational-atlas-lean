"""Second check of sections 2.4 and 9.2. No imports from proof or geometry libraries."""
import json
from itertools import combinations,product
from collections import Counter
from pathlib import Path
tallies=Counter()
def det(m):
    u=[list(r) for r in m]
    sig=1
    p=1
    if not m:return 1
    for i in range(len(u)-1):
        if u[i][i]==0:
            j=next((j for j in range(i+1,len(u)) if u[j][i]),None)
            if j is None:return 0
            u[i],u[j]=u[j],u[i]
            sig=-sig
        a=u[i][i]
        for j in range(i+1,len(u)):
            for k in range(i+1,len(u)):
                c,b=divmod(a*u[j][k]-u[j][i]*u[i][k],p)
                assert not b
                u[j][k]=c
        p=a
    return sig*u[-1][-1]
def determinant(A,r=-1,c=-1):
    rows=[row for i,row in enumerate(A) if i!=r%len(A)]
    return det([row[:c%len(A)]+row[c%len(A)+1:] for row in rows])
def mm(A,B):return [[sum(x*y for x,y in zip(u,v)) for v in zip(*B)] for u in A]
def transpose(A):return list(map(list,zip(*A)))
def diag(A,w):return [[x*y for x,y in zip(row,w)] for row in A]
def rank(m):
    basis={}
    for row in m:
        x=sum((a%2)<<j for j,a in enumerate(row))
        while x:
            k=x&-x
            if k not in basis:
                basis[k]=x
                break
            x^=basis[k]
    return len(basis)
def word_states(w):
    visits=[]
    n=len(w)
    k=0
    for _ in range(max(map(abs,w))+1):
        for i,g in enumerate(w):
            if k==abs(g)-1:visits.append((i,1));k+=1
            elif k==abs(g):visits.append((i,0));k-=1
        if k==0:break
    assert len(visits)==2*n
    d=[[k for k,(j,b) in enumerate(visits) if j==i] for i in range(n)]
    A=[[int(a<c<b<e or c<a<e<b) for a,b in d] for c,e in d]
    # gap labels move between consecutive letters of a given index h.
    gap={abs(h):i for i,h in enumerate(w)}
    gap[0]=-1
    gap[max(gap)+1]=-2
    edges=[[],[]]
    for i,h in enumerate(map(abs,w)):
        edges[h%2].append((i,gap[h]))
        edges[1-h%2].append((gap[h-1],gap[h+1]))
        gap[h]=i
    matrices=[[[int(z==a)-int(z==b) for a,b in pairs]
               for z in sorted({j for edge in pairs for j in edge})] for pairs in edges]
    B,C=matrices
    assert len(B)+len(C)==n+2
    p=[int(abs(g)%2==0) for g in w]
    signs=[1-2*t for t in p]
    assert all(not any(row) for row in mm(diag(B,signs),transpose(C)))
    for col,mat in enumerate((B,C)):
        M=[[a^((p[i]^col) if i==j else 0) for j,a in enumerate(row)] for i,row in enumerate(A)]
        assert [[x%2 for x in row] for row in mm(M,M)]==M
        assert rank(M)+rank(mat)==n and rank(mat)==len(mat)-1
        assert not any(a%2 for row in mm(M,transpose(mat)) for a in row)
        assert abs(determinant(mm(mat,transpose(mat))))%2
        tallies['incidence and binary rank']+=1
    # Mutate one incidence without transporting it to the other graph.
    for h in range(n):
        off=signs[:]
        off[h]=-off[h]
        survives=not any(t for row in mm(diag(B,off),transpose(C)) for t in row)
        assert survives==any(all(not row[h] for row in Y) for Y in (B,C))
        tallies['loop or bridge sign blind']+=int(survives)
        tallies['one sign mutant caught']+=int(not survives)
    X=[int(g<0) for g in w]
    found={}
    nonunits=0
    for j in range(3):
        for subset in combinations(range(n),j):
            x=[u^(i in subset) for i,u in enumerate(X)]
            S=[1-2*(u^b) for u,b in zip(x,p)]
            events=[(j,v^x[j]) for j,v in visits]
            recent=next(i for i,b in reversed(events) if not b)
            W=[[0]*n for _ in range(n)]
            for i,b in events:
                if b:W[i][recent]+=2
                else:W[i][recent]-=1;W[i][i]-=1;recent=i
            D=abs(determinant(W))
            assert D%2
            for mat in (B,C):
                L=mm(diag(mat,S),transpose(mat))
                assert abs(determinant(L))==D
                if j==0:
                    for a,b in product(range(len(mat)),repeat=2):
                        assert abs(determinant(L,a,b))==D
                        tallies['all Laplacian base minors']+=1
            if j==0:
                for a,b in product(range(n),repeat=2):
                    assert abs(determinant(W,a,b))==D
                    tallies['all Fox base minors']+=1
            found[subset]=((D if D%4==1 else -D)-1)//4%4
            if j==2:
                a,b=subset
                c=(found[(a,)]+found[(b,)]-found[()]-found[subset])%4
                assert c==A[a][b]*(-1)**(X[a]+X[b])%4
                tallies['signed mixed']+=1
            tallies['signed starts']+=1
    tallies['words']+=1
for w in json.load(open('../geometry/braids.json')).values():word_states(w)
print("Catalogue alone",tallies)
for w in [[1],[-1],[1,2],[-1,2],[1,2,3],[1,-2,3,-4],[1,2,-2,1,1,2,2,2],[1,1,1,2,2,2,3]]:
 word_states(w)
print("With controls",tallies)

# All-generator skeletons. Name signs zero except switched positions.
def knot(w,h):
    perm=list(range(h))
    for a in w:perm[a-1],perm[a]=perm[a],perm[a-1]
    i=0
    for j in range(1,h+1):
        i=perm[i]
        if i==0:return j==h
for h,n in [(2,9),(3,8),(4,7),(5,6)]:
    for j in range(1,n+1):
        for w in product(range(1,h),repeat=j):
            if knot(w,h):
                word_states(w)
                tallies['extra skeleton']+=1
print('With catalogue, controls and positive skeletons',tallies)
