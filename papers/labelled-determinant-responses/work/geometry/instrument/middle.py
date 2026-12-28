"""Exact 22.5-degree extension to Tree-And-Knot-Lab's Bernstein proof.
cos(pi/8)=A/2, sin(pi/8)=A*(sqrt(2)-1)/2, A=sqrt(2+sqrt(2)).
Represent each coefficient as (a,b,c) for a + A*(b+c*sqrt(2)).
Only addition and scaling by nonnegative integers are needed for subdivision."""
import continuous as old
from math import comb,pi,atan
def sign(a,b,c):
    d=old.sign(b,c)
    if not a:return d
    if not d or a*d>0:return (a>0)-(a<0)
    u=b*b+2*c*c
    v=2*b*c
    # Sign of a^2 - (2+sqrt(2))*(b+c*sqrt(2))^2.
    return ((a>0)-(a<0))*old.sign(a*a-2*u-2*v,-u-2*v)
def bernstein(q,offset):
    for i,((a,b,c),den,h) in enumerate(old.planes,1):
        L=[]
        for x,y,z,d in old.point(q):
            if offset:x-=20*d;y-=5*d
            u=a*x+c*z
            v=c*x-a*z
            L.append((10*den*b*y-627*h*d,5*den*(u-v),5*den*v))
        yield i,[tuple(sum(L[j][r]*comb(k,j)*(old.W//comb(10,j)) for j in range(k+1)) for r in range(3)) for k in range(11)]
def halves(L):
    P=[];Q=[]
    for j in range(11):
        for row,T in ((L[0],P),(L[-1],Q)):
            T.append(tuple(a<<(10-j) for a in row))
        L=[tuple(a+b for a,b in zip(x,y)) for x,y in zip(L,L[1:])]
    return P,Q[::-1]
def isolate(rows,quad,num=0,depth=0):
    assert depth<65
    active=[]
    for i,row in rows:
        s=[sign(*t) for t in row]
        if min(s)>0:return
        if max(s)>=0:active.append((i,row,s))
    if not active:return
    if len(active)==1 and depth>=26:
        i,row,s=active[0]
        v=[x for x in s if x]
        if s[0]*s[-1]<0 and sum(a!=b for a,b in zip(v,v[1:]))==1:
            yield (s[0]*i,quad,num,depth)
            return
    left=[];right=[]
    for i,row,s in active:
        a,b=halves(row)
        left.append((i,a));right.append((i,b))
    yield from isolate(left,quad,2*num,depth+1)
    yield from isolate(right,quad,2*num+1,depth+1)
if __name__=="__main__":
    for shift in [0,1]:
        hits=[hit for q in range(4) for hit in isolate(bernstein(q,shift),q)]
        assert [h[0] for h in hits]==[[25,-5,27,-20,1,-12],[30,-6,1,-7]][shift]
        print('shift',shift,'yaw 22.5', [h[0] for h in hits])
        for i,q,k,d in hits:
            print(i,'quadrant',q,'w in',k,k+1,'over',2**d,'t approx',q*pi/2+2*atan((k+.5)/2**d))
