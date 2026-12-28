"""Marked torus windows and exact detector checks. Python 3.10+, SymPy.
All decisions are rational or certified polynomial signs. Trig floats are plotting aids.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import floor, pi, cos, sin, sqrt, comb, lcm, isqrt
import csv, hashlib, json
import sympy as S
if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")
ROOT=Path(__file__).resolve().parent

def write(name,head,rows):
    with (ROOT/name).open('w',newline='') as out:
        tab=csv.writer(out,lineterminator='\n')
        tab.writerow(head.split())
        tab.writerows(rows)

def H(v):
    v=min(1,max(0,v))
    return v**3*(10-15*v+6*v*v)

def angle(x,name):
    if name=='A': return -x
    if name=='C': return -5*x
    j=floor(3*x)
    return 2*(j+H(18*x-6*j-4))-x

def torus():
    # x is time as a fraction of the period. Gate y=0, X>0 is L(x) integer.
    # For B each level is crossed once on the increasing part of its ramp.
    assert H(Q(1,4))==Q(53,512) and H(Q(3,4))==Q(459,512)
    assert 3*4*(H(Q(3,4))-1-H(Q(1,4)))+2==Q(-31,64)
    rows=[]
    for name in ['A','B','C']:
        roots=[(Q(i,5),Q(i,5),-i,-1) for i in range(5 if name=='C' else 1)]
        if name=='B':
            for j in range(3):
                for k in (2*j,2*j+1):
                    a,b=Q(6*j+4,18),Q(6*j+5,18)
                    assert angle(a,name)<k<angle(b,name)
                    for _ in range(76):
                        z=(a+b)/2
                        if angle(z,name)<k:a=z
                        else:b=z
                    assert angle(a,name)<k<angle(b,name)
                    roots.append((a,b,k,1))
        assert sum(r[3] for r in roots)==dict(A=-1,B=5,C=-5)[name]
        for a,b,k,d in roots:
            x=float((a+b)/2)
            rows.append((name,a,b,k,d,format(x,'.15f'),format(1.32+.78*cos(6*pi*x),'.13f'),format(.78*sin(6*pi*x),'.13f')))
    write('side_hits.csv','curve lower_time upper_time level sign time_approx X_approx Z_approx',rows)
    print('Gate from the marked seam, A/B/C:',*[tuple(r[4] for r in rows if r[0]==n) for n in 'ABC'])
    schedules=[]
    for n,offset in [(12,0),(120,0),(126,0),(126,Q(1,4)),(131,0),(132,0)]:
        schedules.append((f'even-{n}-{offset}',[Q(i,n)+offset for i in range(n)]))
    v=[Q(0),Q(9,25),Q(1,2),Q(16,25),Q(182,75),Q(316,75)]
    for n in (4,6):
        schedules.append((f'placed-{3*n}',[Q(j,3)+(4+k)/18 for j in range(3) for k in v[:n]]))
    for (key,xs),target in zip(schedules,[-1,-1,2,5,4,5,5,5]):
        result=[]
        for name in 'ABC':
            diff=[angle(b,name)-angle(a,name) for a,b in zip(xs,xs[1:]+[xs[0]+1])]
            wrapped=[d-floor(d+Q(1,2)) for d in diff]
            assert max(map(abs,wrapped))<Q(1,2)
            if key=='placed-18': assert max(map(abs,diff))<=Q(67,135)
            result.append(sum(wrapped))
        assert result==[-1,target,-2 if key=='placed-12' else -5]
        print(key,*result)
    # Offsets are fractions of a cycle. Also test a quarter step.
    assert 2*(H(Q(4,5))-H(Q(1,5)))-Q(7,30)==Q(28781,18750)>Q(3,2)
    assert all((angle(Q(j,12),'A')-angle(Q(j,12),'B')).denominator==1 for j in range(12))
    xs=[(i+Q(1,4))/126 for i in range(126)]
    increments=[angle(b,'B')-angle(a,'B') for a,b in zip(xs,xs[1:]+[xs[0]+1])]
    assert sum(d-floor(d+Q(1,2)) for d in increments)==2
    print('126, offset 1/4 step (not 1/4 cycle), B = 2')

def planes():
    raw=(ROOT/'nest'/'shape.raw').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='e279d79943f631a8f4fcb1dcf9ebcd8ccdd69623675186213ffa7221314e905d'
    d=json.loads(raw.decode().split('=',1)[1].strip(' ;\n'),parse_float=S.Rational)
    v=[S.Matrix([z,y,-x]) for x,y,z in d['vertices']]
    assert len(v)==58 and set(d['faces'][26])&set(d['faces'][29])=={6,13}
    n={}
    for j,face in enumerate(d['faces'],1):
        a,b,c=(v[i] for i in face[:3])
        raw=(b-a).cross(c-a)
        n[j]=raw/raw.dot(a)
    assert len(n)==34 and n[17]==S.Matrix([0,0,-1])
    return n

w,u=S.symbols('w u',real=True)
D=(1+w*w)**5
def trefoil(quad):
    # Numerator of stereographic parametrization in the quadrant's local w.
    def cs(k):
        z=S.expand((S.I**quad*(1+S.I*w)**2)**k*(1+w*w)**(5-k))
        return z.as_real_imag()
    a,b=cs(1)
    c,d=cs(2)
    e,f=cs(5)
    return S.Matrix([132*c+39*(e+a),-132*d-39*(f-b),78*cs(3)[1]])/100

def bern(expr,axis,lo,hi,n):
    p=S.Poly(expr,axis)
    assert p.degree()<=n
    vals=[]
    for k in range(n+1):
        v=sum(p.nth(i)*comb(i,k)*lo**(i-k) for i in range(k,n+1))*(hi-lo)**k
        vals.append(v)
    return [sum(vals[j]*comb(i,j)/S.Integer(comb(n,j)) for j in range(i+1)) for i in range(n+1)]

def grazing(n):
    a,b=S.Rational(3999999,4000001),S.Rational(4000,4000001)
    R=S.Matrix([[0,b,a],[0,a,-b],[-1,0,0]])
    assert R.T*R==S.eye(3) and R.det()==1
    def f(center,rotation,i):
        return (rotation*n[i]).dot(X-S.Matrix([center*D,0,0]))-S.Rational(57,100)*D
    X=trefoil(0)
    lo,hi=S.Rational('2.6700008'),S.Rational('2.6700009')
    end=S.Rational(1,3840)
    for c,r in [(lo,R),(hi,R),(S.Rational('2.67'),S.Matrix([[0,0,1],[0,1,0],[-1,0,0]]))]:
        for i in n:
            if i!=17:assert max(bern(f(c,r,i),w,S.Integer(0),end,10))<0
        p=S.Poly(f(c,r,17),w)
        assert p.degree()==10 and p.LC()>0
        roots=p.intervals(eps=S.Rational(1,10**20))
        if c==lo:
            assert len(roots)==2 and all(k==1 and 0<x<y<end for (x,y),k in roots)
            (l,h),(r,s)=(v for v,k in roots)
            assert h<S.Rational(1,8000)<r and p.eval(0)>0
            # Bounds on 2 arctan(w) by alternating terms on this small interval.
            lower=lambda z:2*(z-z**3/3)
            upper=lambda z:lower(z)+2*z**5/5
            aa,bb,cc,dd=lower(l),upper(h),lower(r),upper(s)
            assert S.Rational('.00018640258346')<aa<bb<S.Rational('.00018640258348')
            assert S.Rational('.00035834446895')<cc<dd<S.Rational('.00035834446896')
            # Machin identity to bracket the grid phase.
            def ar(z,m):return sum((-1)**i*z**(2*i+1)/(2*i+1) for i in range(m))
            def tau(m,k):return 32*ar(S.Rational(1,5),m)-8*ar(S.Rational(1,239),k)
            t0,t1=tau(12,13),tau(13,12)
            assert bb<t0/23040<t1/23040<cc<dd<t0/11520
            assert 36542*(dd-aa)<t0<t1<36543*(cc-bb)
            assert 3*11520*(dd-aa)<t0<t1<4*11520*(cc-bb)
            print('Face 17, entry and exit in radians',tuple(format(float(z),'.15g') for z in (aa,dd)))
            print('Uniform minimum 36543. Unknown offset, 4 grids of 11520. Zero offset misses both contacts. Half step hits the interior.')
        elif c==hi: assert roots==[]
        else: assert roots==[((0,0),2)]

def carrier(n):
    assert max(v.dot(v) for v in n.values())<S.Rational('1.000001')**2
    # Named-path endpoint support and radius bounds.
    assert n[4][0]>S.Rational(9,10) and n[4][1]>0
    qlo,qhi=S.Rational('.541'),S.Rational('.542')
    q=S.sqrt(1-S.sqrt(2)/2)
    assert qlo<q<qhi
    for angle,lo,hi,cap in [(3,S.Rational('.382'),S.Rational('.383'),S.Rational('.93')),
                            (7,S.Rational('-.924'),S.Rational('-.923'),S.Rational('.54'))]:
        assert lo<S.cos(S.pi*angle/8)<hi
        mind=1+qlo*qlo+2*min(qlo*lo,qhi*lo)
        maxd=1+qhi*qhi+2*max(qlo*hi,qhi*hi)
        assert mind>0
        if angle==3:assert 2*qlo*(1+lo)>cap**2*maxd
        else:assert 2*qhi*(1+hi)<cap**2*mind
    assert S.cos(S.pi/16)>S.Rational('.98')
    a=Q('0.17324')
    assert 2*a*a<Q('.246')**2 and Q('.115')*Q(11,7)<Q('.19')
    assert Q('.57')/Q('1.000001')-Q('.246')>Q('.323999')
    assert Q('.57')/Q('1.000001')-Q('.28')>Q('.289999')
    assert (1+Q(14,17)*Q(110,7))*(1+Q(14,17)*Q(220,7))<380
    Z=S.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
    X=S.diag(1,-1,-1)
    P=[(-1,1,0),(1,1,0),(1,-1,0),(-1,-1,0)]
    def ports(m):return ''.join('ABCD'[P.index(tuple(m*S.Matrix(x)))] for x in P)
    codes=[ports(m) for m in [Z,X*Z,Z.T*X.T*X*Z,X.T*Z.T*X*Z]]
    assert codes==['DABC','ADCB','ABCD','CDAB']
    print('Ports after Z, XZ, ordered undo, wrong undo',*codes)
    assert Q(6,5)**2<2
    print('Cube clearance control',float(a/5),float(a)*(1.2-sqrt(2)))

def yaw_residuals(n,q):
    x,y,z=trefoil(q)
    Y=S.Matrix([(1-u*u)*x-2*u*z,(1+u*u)*y,(1-u*u)*z+2*u*x])
    return {j:S.expand(v.dot(Y)-S.Rational(627,1000)*D*(1+u*u)) for j,v in n.items()}

def integers(expr):
    p=S.Poly(expr,w,u,domain='QQ')
    den=lcm(*(int(c.q) for c in p.coeffs()))
    return den,[(int(den*p.nth(i,0)),int(den*p.nth(i,1)),int(den*p.nth(i,2))) for i in range(11)]

def at(c,y):
    r,s=y.numerator,y.denominator
    return [a*s*s+b*r*s+d*r*r for a,b,d in c[1]]

def numerator(coeff,x):
    r,s=x.numerator,x.denominator
    acc=coeff[-1]
    scale=s
    for k in reversed(coeff[:-1]):
        acc=acc*r+k*scale
        scale*=s
    return acc

def advance(t,h):
    return (t+h)/(1-t*h)

def arc(n,curves):
    a,b=S.Rational(7,8),S.Rational(179,200)
    low,high=S.Rational('.23'),S.Rational('.28')
    def matrix(expr):
        return [bern(v,u,low,high,2) for v in bern(expr,w,a,b,10)]
    def positive(expr):return min(min(v) for v in matrix(expr))>0
    p=curves[1]
    for j,f in p.items():
        if j not in (27,30):
            assert positive(-f)
            continue
        tab=matrix(f)
        assert min(tab[0])>0 and max(tab[-1])<0
        assert positive(S.expand(10*w*f-(1+w*w)*f.diff(w)))
        assert positive(S.expand((1 if j==30 else -1)*((1+u*u)*f.diff(u)-2*u*f)))
    v=n[30]-n[27].dot(n[30])/n[27].dot(n[27])*n[27]
    m2=Q(v.dot(v))
    assert m2>0
    for j in n:
        if j not in (27,30):assert positive(S.expand(v.dot(n[j])/v.dot(v)*p[30]-p[j]))
    c={j:integers(p[j]) for j in (27,30)}
    def location(t):
        assert Q('.23')<=t<=Q('.28')
        l,h=Q(a),Q(b)
        g=at(c[27],t)
        for _ in range(88):
            mid=(l+h)/2
            if numerator(g,mid)>0:l=mid
            else:h=mid
        return l,h
    def later(t):
        l,h=location(t)
        g=at(c[30],t)
        if numerator(g,l)<0:return 27
        if numerator(g,h)>0:return 30
        raise ArithmeticError("unresolved order")
    def distance(t):
        def bound(x):
            r=numerator(at(c[30],t),x)
            assert r<0
            den=c[30][0]*(x.denominator**2+x.numerator**2)**5*(t.denominator**2+t.numerator**2)
            d=Q(r,den)**2/m2
            k=10**17
            a=isqrt(d.numerator*k*k//d.denominator)
            return Q(a,k),Q(a+1,k)
        l,h=location(t)
        return bound(l)[0],bound(h)[1]
    left=Q('0.264476955366397560978')
    right=Q('0.264476955366397560979')
    assert later(left)==27 and later(right)==30
    step=Q(1,64)
    cl,ch=advance(left,-step),advance(right,-step)
    dl=distance(ch)[0]
    dh=distance(cl)[1]
    assert Q('.02287753159')<dl<dh<Q('.02287753161')
    print('Critical yaw tangent',format(float(left),'.14f'),'lead',float(cl),'edge-distance threshold',float(dl))
    results=[]
    defects=[0,0,0,0]
    tolerances=[Q(1,10000),Q(1,2000),Q(1,1000),Q(1,400)]
    for i in range(2300,2631):
        t=Q(i,10000)
        lo,hi=distance(t)
        label=later(advance(t,step))
        assert ((label==27 and lo>dh) or (label==30 and hi<dl))
        signs=[]
        for k,e in enumerate(tolerances):
            sep=lo>dh+e or hi<dl-e
            if not sep:
                assert hi<dl+e and lo>dh-e
                defects[k]+=1
            signs.append(label if sep else '?')
        results.append((t,format(float((lo+hi)/2),'.13f'),label,*signs))
    assert [sum(row[2]==i for row in results) for i in (27,30)]==[179,152]
    assert defects==[2,8,15,38]
    write('seam.csv','u distance_approx next_face err_1e-4 err_5e-4 err_1e-3 err_25e-4',results)
    print('331 local comparisons: 179 on 27 and 152 on 30. Unresolved at four radii',*defects)
    for seed,h in [(Q(1,127),Q(1,48)),(Q(1,97),Q(1,128))]:
        t=seed
        for _ in range(15):t=advance(t,step)
        assert later(t)==27 and later(advance(t,step))!=later(advance(t,h))
        print('Trigger',seed,'local edge distance',format(float(distance(t)[0]),'.13f'),'next',later(advance(t,step)),'changed',h,later(advance(t,h)))

def history(curves):
    # Isolate every boundary contact using all four quarter arcs and integer
    # Bernstein coefficients with positive common factors suppressed.
    polys=[{j:integers(f) for j,f in q.items()} for q in curves]
    L=lcm(*(comb(10,k) for k in range(11)))
    def initial(c,t):
        a=at(c,t)
        return [sum(comb(i,k)*(L//comb(10,k))*a[k] for k in range(i+1)) for i in range(11)]
    def halves(p):
        a=[];b=[]
        for j in range(11):
            a.append(p[0]<<(10-j));b.append(p[-1]<<(10-j))
            p=[x+y for x,y in zip(p,p[1:])]
        return a,b[::-1]
    def isolate(rows,depth=0):
        assert depth<=70
        active=[]
        for j,row in rows:
            if min(row)>0:return []
            if max(row)>=0:active.append((j,row))
        if not active:return []
        if len(active)==1:
            j,row=active[0]
            s=[z>0 for z in row if z]
            if row[0]*row[-1]<0 and sum(x!=y for x,y in zip(s,s[1:]))==1:
                return [j if s[0] else -j]
        l=[];r=[]
        for j,row in active:
            x,y=halves(row)
            l.append((j,x));r.append((j,y))
        return isolate(l,depth+1)+isolate(r,depth+1)
    def word(t):
        return sum((isolate([(j,initial(c,t)) for j,c in q.items()]) for q in polys),[])
    t=[Q(1,127),Q(1,97)]
    rows=[]
    for i in range(17):
        a,b=map(word,t)
        rows.append([i,*t,' '.join(map(str,a)),' '.join(map(str,b))])
        t=[advance(x,Q(1,64)) for x in t]
    write('marked_history.csv','step u_A u_B word_A word_B',rows)
    print('Differences between signed words',[(i,a,b) for i,_,_,a,b in rows if a!=b])
    assert all(a==b for _,_,_,a,b in rows[:16])
    assert rows[-1][3:]==['25 -5 27 -20 1 -12','25 -5 30 -20 1 -12']


def strip(curves):
    """All contacts outside the special rectangle over an interval of yaws."""
    def bnet(f,a,b):
        U,V=S.Rational(264,1000),S.Rational(265,1000)
        A=[bern(z,u,U,V,2) for z in bern(f,w,a,b,10)]
        d=lcm(*(int(x.q) for row in A for x in row))
        return [[int(d*x) for x in row] for row in A]
    def split(A):
        L=[];R=[]
        for j in range(11):
            L.append([s<<(10-j) for s in A[0]])
            R.append([s<<(10-j) for s in A[-1]])
            A=[[x+y for x,y in zip(r,s)] for r,s in zip(A,A[1:])]
        return L,R[::-1]
    def recurse(banks,depth=0):
        assert depth<=20
        waiting=[]
        for j,A in banks:
            if min(map(min,A))>0:return []
            if max(map(max,A))>=0:waiting.append((j,A))
        if not waiting:return []
        if len(waiting)==1:
            j,A=waiting[0]
            for s in [1,-1]:
                if min(s*x for x in A[0])>0 and max(s*x for x in A[-1])<0 and all(
                  s*(x-y)>0 for r,v in zip(A,A[1:]) for x,y in zip(r,v)):
                    return [s*j]
        left=[];right=[]
        for j,A in waiting:
            x,y=split(A)
            left.append((j,x));right.append((j,y))
        return recurse(left,depth+1)+recurse(right,depth+1)
    word=[]
    for q,p in enumerate(curves):
        bounds=[(0,Q(7,8)),(Q(179,200),1)] if q==1 else [(0,1)]
        for a,b in bounds:
            if a==Q(179,200):word.append('entry')
            word+=recurse([(j,bnet(f,S.Rational(a),S.Rational(b))) for j,f in p.items()])
    print('Uniform strip 0.264 <= u <= 0.265',word)
    assert word==[25,-5,'entry',-20,1,-12]

if __name__=='__main__':
    torus()
    n=planes()
    carrier(n)
    grazing(n)
    curves=[yaw_residuals(n,q) for q in range(4)]
    history(curves)
    arc(n,curves)
    strip(curves)
