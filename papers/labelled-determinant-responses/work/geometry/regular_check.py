"""Exact finite controls for regular.tex. Python 3, standard library only."""
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations, permutations
from math import gcd


def sub(a,b):
    return a[0]-b[0],a[1]-b[1]


def cross(a,b):
    return a[0]*b[1]-a[1]*b[0]


def cmp(a,b):
    def half(v):
        return int(v[1]<0 or (v[1]==0 and v[0]<0))
    return half(a)-half(b) or cross(b,a)


def overlap(e,f):
    a,b=e
    c,d=f
    if any(max(a[k],b[k])<min(c[k],d[k]) or
           max(c[k],d[k])<min(a[k],b[k]) for k in (0,1)):
        return False
    ab,cd=sub(b,a),sub(d,c)
    return (cross(ab,sub(c,a))*cross(ab,sub(d,a))<=0 and
            cross(cd,sub(a,c))*cross(cd,sub(b,c))<=0)


def family(q,alternate=True):
    # All coordinates in tenths. Each directed polyline k arrives at visit k.
    assert q>=2
    m=5*(q-1)
    vertices={'a':(m,-100*q),'b':(m,100*q)}
    vertices.update({i:(10*i,0) for i in range(q)})
    O=list(range(q))
    word=['a','b']+O+(['a','b'] if q%2 else ['b','a'])+O[::-1]
    rays={x:{} for x in vertices}
    pieces=[]
    n=len(word)
    for k,b in enumerate(word):
        a=word[k-1]
        u,v=vertices[a],vertices[b]
        pts=[u]
        if k in (1,q+3):
            pts.append((m+(20*q if k==1 else -20*q),0))
        elif isinstance(a,int) and isinstance(b,int):
            i=min(a,b)
            direction=-1 if a<b else 1
            pts.append((10*i+5,direction*(-1 if alternate and i%2 else 1)))
        pts.append(v)
        rays[a][k]=sub(pts[1],u)
        rays[b][k]=sub(pts[-2],v)
        pieces.extend(zip(pts,pts[1:]))
    assert len(pieces)==4*q+4
    for e,f in combinations(pieces,2):
        common=set(e).intersection(f)
        if common:
            assert len(common)==1
            p=common.pop()
            x=sub(next(iter(set(e)-{p})),p)
            y=sub(next(iter(set(f)-{p})),p)
            assert cross(x,y) or x[0]*y[0]+x[1]*y[1]<0
        else:
            assert not overlap(e,f)
    misses=[]
    for site,dirs in rays.items():
        l,r=[k for k,s in enumerate(word) if s==site]
        v=not q%2 if site=='a' else q%2 if site=='b' else site%2
        assert v==((l+(site in ('a','b') and not q%2))%2)
        target=[l+1,r+1,l,r] if v else [l+1,r,l,r+1]
        if alternate:
            # Rays U,u,V,v, with vectors proportional to the angle table.
            U,u,V,v=(l+1)%n,l,(r+1)%n,r
            H=100*q
            if site=='a':
                listed=[(1,5),(-m,H),(m,H),(-1,5)]
                if q%2:listed[2:]=listed[2:][::-1]
            elif site=='b':
                listed=[(-m,-H),(1,-5),(-1,-5),(m,-H)]
                if q%2:listed[2:]=listed[2:][::-1]
            elif site==0:
                listed=[(5,-1),(m,H),(m,-H),(5,1)]
            else:
                e=(-1)**site
                listed=[(5,-e),(-5,e),(-5,-e),(5,e)]
                if site==q-1:listed[0],listed[3]=(-m,-e*H),(-m,e*H)
            for key,t in zip([U,u,V,v],listed):
                a=dirs[key]
                assert cross(a,t)==0 and sum(x*y for x,y in zip(a,t))>0
        order=sorted(dirs,key=cmp_to_key(lambda i,j:cmp(dirs[i],dirs[j])))
        s=order.index(l+1)
        if order[s:]+order[:s]!=[x%n for x in target]:
            misses.append(site)
    return len(pieces),misses


def cubic():
    c=F(13,96)
    h=F(1,2)
    f=lambda x:x**3+c*(1-4*x*x)+x
    g=lambda x:f(x)-2*x
    assert 1-4*c==F(11,24)
    assert f(-h)==-F(5,8) and g(h)==-F(3,8)
    assert f(-F(1,8))==0 and g(F(1,8))>0>g(F(1,4))
    assert h**3+c==F(25,96)
    print("Cubic c=13/96, AB=-1/8, AC=0, BC strictly in (1/8,1/4).")
    print("Smoothstep shear dy lower bound",1-4*c)


def closure():
    # Nested rectangular returns, x from 2 back to -1. Check the unrounded
    # polyline geometry and the three-cycle of labelled endpoints.
    pts=[]
    for d in (1,2,3):
        y=2-d
        arc=[(2,y),(2+d,y),(2+d,1+d),(-1-d,1+d),(-1-d,y),(-1,y)]
        segments=list(zip(arc,arc[1:]))
        for e in segments:
            assert not any(overlap(e,f) for f in pts)
        pts.extend(segments)
    p=[2,1,0]
    p[0],p[1]=p[1],p[0]
    assert p==[1,2,0]
    print("Three disjoint return paths, final top-to-bottom labels",p)


def transfer(positive,mask):
    # Top, middle, bottom input colours. For c>0 read AB AC BC;
    # c<0 reads BC AC AB. Bits in increasing significance AB, AC, BC, exterior.
    state=[[int(i==j) for j in range(3)] for i in range(3)]
    pairs=[(0,0),(1,1),(0,2)] if positive else [(1,2),(0,1),(1,0)]
    for i,k in pairs+[(0,3)]:
        if k==3:
            boundary=tuple(map(tuple,state))
        u,v=state[i:i+2]
        if mask>>k&1:
            state[i:i+2]=v,[2*y-x for x,y in zip(u,v)]
        else:
            state[i:i+2]=[2*x-y for x,y in zip(u,v)],u
    b=[[z-int(i==j) for j,z in enumerate(row)] for i,row in enumerate(state)]
    assert all(sum(row)==0 for row in b)
    if mask==2:
        assert b==([[5,-3,-2],[4,-3,-1],[-1,0,1]] if positive else
                   [[1,-3,2],[0,1,-1],[-1,4,-3]])
    minors=[abs(b[i][k]*b[j][l]-b[i][l]*b[j][k])
            for i,j in combinations(range(3),2) for k,l in combinations(range(3),2)]
    assert len(set(minors))==1
    return boundary,gcd(*minors)


def masks():
    orders={sum((p[i]>p[j])<<k for k,(i,j) in enumerate(combinations(range(3),2)))
            for p in permutations(range(3))}
    assert set(range(8))-orders=={2,5}
    vals=[]
    for m in range(16):
        X,u=transfer(True,m)
        Y,v=transfer(False,m)
        assert (X==Y)==(u==v)==((m%8) in orders)
        vals.append((u,v))
    assert [(i,*row) for i,row in enumerate(vals) if row[0]!=row[1]]==[
        (2,3,1),(5,1,5),(10,1,5),(13,3,1)]
    return vals


def main():
    sizes=[family(q) for q in range(2,65)]
    assert not any(misses for n,misses in sizes)
    print("Tent drawing q=2..64, exact segment-pair tests",
          sum(n*(n-1)//2 for n,m in sizes),"rotation misses 0")
    n,wrong=family(3,False)
    assert wrong
    print("Negative control q=3, constant-side lenses fail at",wrong)
    cubic()
    closure()
    vals=masks()
    print("Boundary transfer equal for all six strict masks only.")
    print("Mask in decimal, positive-c and negative-c closure determinants")
    for m,row in enumerate(vals):
        print(m,*row)
    print("PASS exact finite controls. The all-q and continuous arguments are in regular.tex.")


if __name__=='__main__':
    main()
