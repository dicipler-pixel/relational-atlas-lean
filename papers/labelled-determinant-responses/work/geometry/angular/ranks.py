"""Exact tests for Face Lab axes. Python 3, SymPy, no network or input file."""
from itertools import combinations
from pathlib import Path
import csv
import sympy as s

H2=s.Matrix([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
assert H2.T*H2==4*s.eye(3)
spans=[s.Matrix([int(i<=k<j) for k in range(4)])
       for i,j in combinations(range(5),2)]
walls=[a-b for a,b in combinations(spans,2) if min(a-b)<0<max(a-b)]
def axis(v):
    return tuple(v*(s.sign(next(c for c in v if c))/s.gcd_list(list(v))))
assert len(walls)==20 and len({axis(w) for w in walls})==15
walls.extend(s.eye(4)[:,j] for j in range(4))
A=sorted({axis(H2.T*w) for w in walls})
assert len(A)==17
R=s.Matrix([[3,-6,-2],[-6,-2,-3],[2,3,-6]])/7
Z=s.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
def rotate(M):
    assert M.det()==1 and M.T*M==s.eye(3)
    return [axis(M*s.Matrix(a)) for a in A]
B=rotate(R)
C=rotate(Z)
def mat(d,V):
    powers=[(i,j,d-i-j) for i in range(d+1) for j in range(d-i+1)]
    return s.Matrix([[a**i*b**j*c**k for i,j,k in powers] for a,b,c in V])
# Use raw integer directions, equivalent to multiplying each unit row by
# (a^2 + b^2 + c^2)^(d/2). This cannot change the rank.
for d in [2,4,6]:
    ranks=[mat(d,L).rank() for L in (A,A+C,A+B)]
    print('degree',d,'coefficients',mat(d,A).cols,'initial, with Z90, with R',ranks)
    assert ranks=={2:[6,6,6],4:[15,15,15],6:[17,24,28]}[d]
M=mat(6,A+B)
pivot=M.T.rref()[1]
cert=M.extract(pivot,list(range(28))).det()
assert cert and list(pivot[:17])==list(range(17))
print('11 added primitive axes (signs interchangeable)',[B[j-17] for j in pivot[17:]])
print('raw integer determinant of 28 independent rows',cert)
X,Y,Z=s.symbols('x y z')
def modes(x,y,z):
    return x*(y*y-z*z),z*(x*x+6*x*y+2*y*y-z*z)
for f in modes(X,Y,Z):
    assert sum(s.diff(f,v,2) for v in [X,Y,Z])==0
def intensities(a):
    u,v=modes(*a)
    den=sum(z*z for z in a)**3
    return s.Rational((u-v)**2,den),s.Rational(u*u+v*v,den)
assert all(intensities(a)[0]==intensities(a)[1] for a in A)
probe=R*s.Matrix([1,1,1])
assert tuple(probe*7)==(-5,-11,-1)
p,q=intensities(probe)
assert (p,q)==(s.Rational(16,147**3),s.Rational(715216,147**3))
print('First orientation, equal at',2*len(A),'signed directions')
print('Second orientation, different on',sum(intensities(a)[0]!=intensities(a)[1] for a in B),'of 17 axes')
print('Rotated (1,1,1)/sqrt(3) yields',p,q,'ratio',q/p)
with (Path(__file__).resolve().parent/'readings.csv').open('w',newline='') as f:
    w=csv.writer(f)
    w.writerow(['frame','raw_x','raw_y','raw_z','basis_row','I_real','I_quadrature'])
    for j,a in enumerate(A+B):
        w.writerow(['initial' if j<17 else 'turned',*a,int(j in pivot),*map(str,intensities(a))])
