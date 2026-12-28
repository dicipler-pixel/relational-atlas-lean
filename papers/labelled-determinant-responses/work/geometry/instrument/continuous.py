"""Exact signed intersections of the analytic bright trefoil and four 34-shell poses.
Run with Python 3.10+ from any directory. Only math.atan in the printed angle
ranges is floating point. All decisions use integers in Z[sqrt(2)]."""
from pathlib import Path
from fractions import Fraction
from math import comb,lcm,atan,pi
from json import loads

def normals():
    path=Path(__file__).resolve().parents[1]/'nest'/'shape.raw'
    geo=loads(path.read_text().split('=',1)[1].strip().rstrip(';'),parse_float=Fraction)
    den=lcm(*(v.denominator for p in geo['vertices'] for v in p))
    points=[tuple(int(t*den) for t in (z,y,-x)) for x,y,z in geo['vertices']]
    for face in geo['faces']:
        p,q,r=(points[k] for k in face[:3])
        a,b,c=(v-u for u,v in zip(p,q))
        d,e,f=(v-u for u,v in zip(p,r))
        n=(b*f-c*e,c*d-a*f,a*e-b*d)
        h=sum(x*y for x,y in zip(p,n))
        assert h
        if h<0:n=tuple(-x for x in n)
        # In world coordinates: 1000 den n dot (p−center) <= 627 |h|.
        yield n,den,abs(h)
planes=list(normals())
assert len(planes)==34
def axis(k,quad,part):
    # (1+w^2)^5 times cos or sin k*t with t=quad*pi/2+2*atan(w).
    coeff=[0]*11
    for j in range(2*k+1):
        f=[1,0,-1,0][(k*quad+j-part)%4]*comb(2*k,j)
        for l in range(6-k):
            coeff[j+2*l]+=f*comb(5-k,l)
    return coeff
def point(quad):
    C=lambda k:axis(k,quad,0)
    S=lambda k:axis(k,quad,1)
    return [(132*a+39*(b+c),-132*d-39*(e-f),78*g,h)
        for a,b,c,d,e,f,g,h in zip(C(2),C(5),C(1),S(2),S(5),S(1),S(3),C(0))]
W=lcm(*(comb(10,j) for j in range(11)))
def bernstein(q,offset,yaw):
    assert yaw in (0,45) and offset in (0,1)
    for i,((a,b,c),den,h) in enumerate(planes,1):
        L=[]
        for x,y,z,d in point(q):
            if offset:x-=20*d;y-=5*d
            u=b*y
            if yaw:v=(a+c)*x+(c-a)*z
            else:u+=a*x+c*z;v=0
            L.append((10*den*u-627*h*d,5*den*v))
        yield i,[(sum(L[j][0]*comb(k,j)*(W//comb(10,j)) for j in range(k+1)),
                 sum(L[j][1]*comb(k,j)*(W//comb(10,j)) for j in range(k+1))) for k in range(11)]
def sign(a,b):
    if a==0:return (b>0)-(b<0)
    if b==0 or a*b>0 or a*a>2*b*b:return 1 if a>0 else -1
    return 1 if b>0 else -1
def halves(L):
    P=[];Q=[]
    for j in range(11):
        for A,(x,y) in ((P,L[0]),(Q,L[-1])):A.append((x<<(10-j),y<<(10-j)))
        L=[(a+c,b+d) for (a,b),(c,d) in zip(L,L[1:])]
    return P,Q[::-1]
def isolate(rows,quad,num=0,depth=0):
    global nodes
    nodes+=1
    assert depth<65,'Unresolved near an edge, seam or multiple root'
    active=[]
    for i,row in rows:
        s=[sign(*t) for t in row]
        if min(s)>0:return
        if max(s)>=0:active.append((i,row,s))
    if not active:return
    if len(active)==1 and depth>=22:
        i,row,s=active[0]
        nonzero=[x for x in s if x]
        if s[0]*s[-1]<0 and sum(a!=b for a,b in zip(nonzero,nonzero[1:]))==1:
            yield (s[0]*i,quad,num,depth)
            return
    left=[];right=[]
    for i,row,s in active:
        a,b=halves(row)
        left.append((i,a));right.append((i,b))
    yield from isolate(left,quad,2*num,depth+1)
    yield from isolate(right,quad,2*num+1,depth+1)
if __name__=="__main__":
    for shift,yaw,target in [(0,0,[29,-5,27,-11,23,-12]),(0,45,[19,-9,30,-20,1,-12]),
                             (1,0,[22,-6,1,-7]),(1,45,[31,-18,7,-12])]:
        nodes=0
        result=[h for i in range(4) for h in isolate(bernstein(i,shift,yaw),i)]
        order=[x[0] for x in result]
        assert order==target
        print('center',('.20 .05 0' if shift else '0 0 0'),'yaw',yaw,'nodes',nodes,'signed faces',order)
        for face,q,n,j in result:
            a,b=(q*pi/2+2*atan((n+k)/(1<<j)) for k in [0,1])
            print('  %+3d  quadrant %d   w interval [%d,%d]/2^%d   t approx [%.9f, %.9f] rad'%(face,q,n,n+1,j,a,b))
    print('PASS all four continuous controls with exact sign tests.')
