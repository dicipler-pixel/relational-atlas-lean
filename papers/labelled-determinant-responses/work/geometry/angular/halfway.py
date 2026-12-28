"""Track the actual numbering. Exact axis algebra uses the ideal wall directions."""
from pathlib import Path
import json, csv
import sympy as s
from sympy.polys.matrices import DomainMatrix
import numpy as np
from ranks import A,mat
P=Path(__file__).resolve().parents[1]
m=json.loads((P/'nest'/'shape.raw').read_text().split('=',1)[1].strip().rstrip(';'))
v=np.array(m['vertices'])
N=np.array(json.loads((P/'sector'/'input.json').read_text())['normals'])
rows=[]
for j,f in enumerate(m['faces'],1):
    vv=v[f]
    n=np.linalg.svd(vv-vv.mean(0))[2][-1]
    n*=np.sign(vv.mean(0)@n)
    dif=np.linalg.norm(N-n,axis=1)
    i=int(dif.argmin())
    assert dif[i]<1e-7
    direction=next(tuple(sign*t for t in a) for a in A for sign in [1,-1]
                   if np.linalg.norm(sign*np.asarray(a,float)/np.linalg.norm(np.asarray(a,float))-N[i])<1e-12)
    x,y,z=direction
    rows.append((j,i+1,x,y,z,z,y,-x))
assert len({r[1] for r in rows})==34 and rows[4]==(5,31,1,-1,-1,-1,-1,-1)
with (P/'angular'/'faces.csv').open('w',newline='') as f:
    out=csv.writer(f)
    out.writerow(['knot_face','eye_face','native_x','native_y','native_z','knot_world_x','knot_world_y','knot_world_z'])
    out.writerows(rows)
print('knot face 5, eye face 31, primitive native then world',rows[4])
q=s.sqrt(2)/2
Y=s.Matrix([[q,0,q],[0,1,0],[-q,0,q]])
def pattern(x,y,z):return x*z*(x*x-z*z)*(x*x+z*z-10*y*y)
initial=[tuple(row[-3:]) for row in rows]
turned=[tuple(Y*s.Matrix(a)) for a in initial]
for frame,rank in [(initial,17),(initial+turned,27)]:
    m=DomainMatrix.from_Matrix(mat(6,frame)).convert_to(s.QQ.algebraic_field(s.sqrt(2)))
    print('exact degree-six rank',m.rank())
    assert m.rank()==rank and all(s.expand(pattern(*a))==0 for a in frame)
t=s.symbols('t',real=True)
n=s.Matrix(initial[4])/s.sqrt(3)
r=s.Matrix([[s.cos(t),0,s.sin(t)],[0,1,0],[-s.sin(t),0,s.cos(t)]])*n
assert s.trigsimp(s.expand_trig(pattern(*r)+8*s.sin(4*t)/27))==0
val=s.simplify(pattern(*r).subs(t,s.pi/8))
assert val==s.Rational(-8,27)
# The only kernel direction vanishes on the endpoints, yet not on this row.
print('middle P',val,'intensities',1+val,1-val,'augmented rank',m.rank()+1)
# On the sphere |P| <= (1-y^2)^2 |1-11y^2| / 4. Check both endpoints and critical points.
u=s.symbols('u')
g=(1-u)**2*(1-11*u)/4
crit=[0,1]+s.solve(s.diff(g,u),u)
lim=max(abs(g.subs(u,y)) for y in crit if 0<=y<=1)
print('bound on |P|',lim)
assert lim<1
# Can we realize these two toy fields by nonnegative mixtures of squared
# cubic harmonics? Yes. All seven entries below are harmonic of degree three.
x,y,z=s.symbols('x y z',real=True)
a=x*x+z*z
v=s.Matrix([x**3-3*x*z*z,3*x*x*z-z**3,x*(a-4*y*y),z*(a-4*y*y),
           y*(x*x-z*z),2*x*y*z,y*(3*a-2*y*y)])
def laplacian(f):return s.expand(sum(s.diff(f,l,2) for l in [x,y,z]))
assert all(laplacian(f)==0 for f in v)
assert laplacian(pattern(x,y,z))==0
D=s.diag(5,5,3,3,30,30,2)/8
C=s.zeros(7)
for i,j,k in [(0,3,1),(1,2,1),(4,5,-12)]:C[i,j]=C[j,i]=s.Rational(k,8)
for pm in [-1,1]:
    M=D+pm*C
    assert s.expand((v.T*M*v)[0]-(x*x+y*y+z*z)**3-pm*pattern(x,y,z))==0
    minors=[M[:i,:i].det() for i in range(1,8)]
    assert min(minors)>0
    print('sign',pm,'Gram leading minors',minors,'positive definite')
print('P is harmonic of degree 6. Both intensities are mixtures of squared cubic harmonics.')
