"""Certify no change of hit count during yaw, including face transitions.
All coefficients and comparisons in this file use exact integers.
See Results.md. Run continuous.py first to determine initial counts."""
from continuous import point,planes,comb,W

def start(quad,offset):
    # w=tan((t-quad*pi/2)/2) in [0,1], v=tan(yaw/2) in [0,5/12].
    # Expand on w, v. Rotate normal by y-yaw. Clear (1+v²)(1+w²)^5.
    for i,((a,b,c),den,h) in enumerate(planes,1):
        coef=[]
        for x,y,z,d in point(quad):
            if offset:x-=20*d;y-=5*d
            fixed=10*den*b*y-627*h*d
            horizontal=10*den*(a*x+c*z)
            middle=20*den*(c*x-a*z)
            u,v,t=fixed+horizontal,middle,fixed-horizontal
            # Convert from power basis on v to degree 2 Bernstein coefficients
            # on [0,5/12], scaled by 144.
            coef.append((144*u,144*u+30*v,144*u+60*v+25*t))
        yield [[sum(coef[j][col]*comb(k,j)*(W//comb(10,j)) for j in range(k+1))
                for k in range(11)] for col in range(3)]

def halve(a):
    L=[];R=[]
    while a:
        j=len(a)-1
        L.append(a[0]<<j);R.append(a[-1]<<j)
        a=[x+y for x,y in zip(a,a[1:])]
    return L,R[::-1]

def check(rows,depth=0):
    global deepest
    deepest=max(deepest,depth)
    if depth>42:raise ValueError('Unresolved. No certificate.')
    possible=[]
    for f in rows:
        if all(min(c)>0 for c in f):return 1 # always outside
        if any(max(c)>=0 for c in f):possible.append(f)
    if not possible:return 1 # always inside
    if any(all((a-b)*s>0 for f in possible for c in f for a,b in zip(c,c[1:]))
           for s in (1,-1)):return 1 # every candidate has the same strict direction
    L=[];R=[]
    # Curve parameter generally changes the inequalities much faster than yaw.
    for f in possible:
        if depth%3==2:
            l,r=zip(*(halve(list(c)) for c in zip(*f)))
            L.append(list(zip(*l)));R.append(list(zip(*r)))
        else:
            l,r=zip(*(halve(c) for c in f))
            L.append(l);R.append(r)
    return 1+check(L,depth+1)+check(R,depth+1)

assert 17**2>2*12**2 # sqrt(2)-1 < 5/12
for offset in (False,True):
    deepest=0
    nodes=sum(check(start(q,offset)) for q in range(4))
    print('shift',offset,'nodes',nodes,'max depth',deepest,'PASS strict crossing condition through 45 degrees')
