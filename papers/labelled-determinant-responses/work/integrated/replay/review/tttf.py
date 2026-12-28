"""A complete integer-coordinate TTTF planar witness."""
from itertools import combinations
from functools import cmp_to_key
X,Y,Z,W=(0,0),(16,0),(4,4),(0,16)
edges=[(X,Y),(Y,(7,7),W),(W,X),(X,(3,1),Z),(Z,W),(W,(9,9),Y),(Y,Z),(Z,(1,3),X)]
def d(p,q):return q[0]-p[0],q[1]-p[1]
def cross(v,w):return v[0]*w[1]-v[1]*w[0]
def orient(p,q,r):return cross(d(p,q),d(p,r))
def positive(p):return p[1]>0 or p[1]==0 and p[0]>0
def left(a,b):
 if positive(a)!=positive(b):return -1 if positive(a) else 1
 c=cross(a,b)
 assert c
 return -1 if c>0 else 1
s=[(a,b) for arc in edges for a,b in zip(arc,arc[1:])]
assert len(s)==12
meet=0
for (a,b),(c,e) in combinations(s,2):
    if {a,b}&{c,e}:
        p,={a,b}&{c,e}
        u,v={a,b,c,e}-{p}
        assert orient(p,u,v)
        meet+=1
    else:
        assert orient(a,b,c)*orient(a,b,e)>0 or orient(c,e,a)*orient(c,e,b)>0
print("12 segments, 66 pairs,",meet,"planned endpoint meetings only")
for pt,expect in zip((X,Y,Z,W),([0,3,7,2],[1,6,0,5],[4,7,3,6],[2,4,1,5])):
    ray={}
    for j,e in enumerate(edges):
        if e[0]==pt:ray[j]=d(pt,e[1])
        if e[-1]==pt:ray[j]=d(pt,e[-2])
    q=sorted(ray,key=cmp_to_key(lambda a,b:left(ray[a],ray[b])))
    j=q.index(expect[0])
    assert q[j:]+q[:j]==expect
    print(pt,expect,ray)
