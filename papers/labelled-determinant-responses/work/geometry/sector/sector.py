"""Full-sector verification from the stored Face 31 parameter decimals. Python + SymPy + NumPy."""
from pathlib import Path
import json,math,numpy as np
import sympy as sp
p=Path(__file__).resolve().parent
data=json.loads((p/'input.json').read_text(),parse_float=sp.Rational)
f=data['face']; w=data['w']; terms=data['wallTerms']
def interval(z):
    return sp.Matrix([1 if z and z[0]<=k<z[1] else 0 for k in range(4)])
W=sp.Matrix.hstack(*(interval(x)-interval(y) for x,y in terms)).T
H=sp.Matrix([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2
g=sp.Matrix([12,5,10,3])
# t = tan(theta/2). A common denominator (1+t^2)^7 clears all signed rates.
t=sp.symbols('t')
u=sp.Poly(1+t*t,t,domain=sp.QQ)
def poly(x):return sp.Poly(x,t,domain=sp.QQ)
r=f['r']; A=sp.Matrix(f['A']); B=sp.Matrix(f['B'])
q=[u+poly(3*r*(b1*(1-t**2)+2*t*b2)/4) for b1,b2 in f['B']]
prod=math.prod(q);n=len(q)
assert all(not b.intervals() and b.eval(0)>0 and b.LC()>0 for b in q)
hom=u**(2*n-1)
G=[2*r*prod*sum(prod.exquo(q[j])*B[j,l] for j in range(n)) for l in range(2)]
N0=[hom*c for c in f['n']]
N1=[sum(G[k]*A[k,j] for k in range(2)) for j in range(3)]
def rates(N):
    Q=W*H; h=W*g
    return [sum(N[k]*(-Q[i,k]/h[i]) for k in range(3)) for i in range(W.rows)]
r0,r1=rates(N0),rates(N1)
def strict(h):
    return h.degree()==hom.degree() and h.LC()>0 and h.eval(0)>0 and not h.intervals()
def run(s):
    y=[a+b*s for a,b in zip(r0,r1)]
    a,b=4,14
    print('sag',s,'tie copies of flat label',[j for j,rj in enumerate(y) if rj==y[a]])
    print('positive 4,14',strict(y[a]),strict(y[b]))
    extra=[]
    for i in range(24):
        if y[i] in (y[a],y[b]):continue
        if not (strict(y[a]-y[i]) or strict(y[b]-y[i]) or strict(y[a]+y[b]-2*y[i])): extra.append(i)
    print('unexcluded',extra)
    q=y[b]-y[a]
    print('gap deg',q.degree(),'at 0 and infinity',float(q.eval(0)),float(q.LC()))
    for (l,h),m in q.intervals(eps=sp.Rational(1,10**18)):
        print('boundary',math.degrees(2*math.atan(float(l)))%360,m)
    return q
if __name__=='__main__':
    for s in [sp.Rational(2,100),sp.Rational(8,100)]:run(s)
    d=sp.Rational(2,25)
    # Collision rates are affine in sag. Establish strict separation at BOTH
    # endpoints, hence everywhere on [0,.08], for all competitors at every angle.
    assert r0[4]==r0[7] and r1[4]==r1[7]
    for s in (0,d):
        for j in (4,14):
            y=r0[j]+r1[j]*s
            assert strict(y)
            for i in range(24):
                if i not in (4,7,14):assert strict(y-(r0[i]+r1[i]*s))
    def flatminusnew(s):return (r0[4]-r0[14])+(r1[4]-r1[14])*s
    assert strict(flatminusnew(0)) and strict(flatminusnew(d/4))
    def bounds(s):
        z=flatminusnew(s)
        assert z.degree()==14 and z.eval(0)>0
        I=z.intervals(eps=sp.Rational(1,10**18))
        assert len(I)==2 and all(m==1 for _,m in I)
        print('exact t brackets',I)
        return sorted(math.degrees(2*math.atan(float(l)))%360 for (l,h),m in I)
    lo,hi=0,80000000
    while hi-lo>1:
        mid=(lo+hi)//2
        if strict(flatminusnew(sp.Rational(mid,10**9))):lo=mid
        else:hi=mid
    assert (lo,hi)==(42182842,42182843)
    assert strict(flatminusnew(sp.Rational(lo,10**9)))
    print('onset between',lo/1e9,hi/1e9)
    small=bounds(sp.Rational(hi,10**9));large=bounds(d)
    def indices(arc):
        return np.where((360*np.arange(256)/256>arc[0])&(360*np.arange(256)/256<arc[1]))[0].tolist()
    print('small open arc',small,'256 samples inside',indices(small))
    print('8% open arc',large,'width',large[1]-large[0])
    # Degree bounds & rational brackets are exact. All displayed angles are approximations.
    assert not indices(small) and indices(large)==list(range(29,136))==np.flatnonzero(w['indicator']).tolist()
    F=np.fft.fft(w['indicator'])
    center=(-np.angle(F[1],deg=True))%360
    print('DC count',F[0].real,'minus phase of first harmonic',center)
    assert abs(center-115.3125)<1e-10
    F[5:-4]=0
    assert max(abs(np.fft.ifft(F).real-np.array(w['fftBack'],float)))<1e-7
    thin=bounds(sp.Rational(42183,10**6))
    assert not indices(thin)
    print('4.2183% open arc',thin,'no hits, nearest adjacent grid angles',73*360/256,74*360/256)
