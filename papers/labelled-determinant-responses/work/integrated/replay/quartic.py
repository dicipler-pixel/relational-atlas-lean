"""S24 angular control. One signed scalar on each antipodal pair. No field evolution assumed."""
import csv, itertools as it
from pathlib import Path
import numpy as np
from mpmath import iv
H=Path(__file__).resolve().parent
iv.dps=38
T=[50,70,90,110,150,180,-45]
P=[(i,j,4-i-j) for i in range(5) for j in range(5-i)]
def frame(deg):
 a=deg*iv.pi/180
 for k in range(4):
  t=(1+4*k)*iv.pi/16
  x,y,z=iv.cos(t),iv.sin(t)*iv.cos(a),iv.sin(t)*iv.sin(a)
  yield [x**i*y**j*z**l for i,j,l in P]
A=[list(frame(t)) for t in T]
V=np.array([[[float(a.mid) for a in row] for row in M] for M in A])
def stack(S):return np.vstack([V[i] for i in S])
def rank(M):return int(np.linalg.matrix_rank(M,tol=1e-9))
G=list(range(7))
for k in range(1,8):
 ranks={rank(stack(s)) for s in it.combinations(G,k)}
 print(k,'frames, ranks',sorted(ranks))
 assert ranks==[{4},{8},{12},{14},{15},{15},{15}][k-1]
def bound(s):
 # Convert approximate left inverse to decimal intervals. Enclose error of L A against I.
 L=iv.matrix([[iv.mpf(format(x,'.16g')) for x in row] for row in np.linalg.pinv(stack(s))])
 D=iv.matrix([r for j in s for r in A[j]])
 def norm(M):return max(sum(abs(M[i,j]) for j in range(M.cols)).b for i in range(M.rows))
 E=norm(L*D-iv.eye(15))
 assert E<iv.mpf('1e-8')
 B=norm(L)/(1-E)
 c=int(float(B.mid))+1
 assert B<c
 return c
S5=list(it.combinations(G,5))
C=[bound(s) for s in S5]
print('All 21 five-frame inversions certified. Uniform infinity bound',max(C))
# Explicit 15-row recovery without interpolation on a grid.
M=np.vstack([V[0],V[1],V[2],V[3,:2],V[4,:1]])
assert M.shape==(15,15) and rank(M)==15
c=np.array([((j*7)%17-8)/8 for j in range(15)])
y=V@c
def decode(y):
 candidates=[]
 for S in S5:
  a=np.linalg.lstsq(stack(S),np.concatenate(y[list(S)]),rcond=None)[0]
  if (np.max(np.abs(V@a-y),axis=1)<1e-9).sum()>=6:candidates.append(a)
 assert candidates and all(np.max(abs(a-candidates[0]))<1e-8 for a in candidates)
 return candidates[0]
errs=[]
for i in G:
 bad=y.copy();bad[i]+=[1,-2,0,3];errs.append(max(abs(decode(bad)-c)))
assert max(errs)<1e-10
print('All seven choices of one damaged frame recovered, coefficient errors below 1e-10.')
# Witness vanishing on the first four planes.
X=np.arange(4)*np.pi/4+np.pi/16
W=np.array([[np.prod(np.sin(t)*np.sin(np.deg2rad(deg-np.array(T[:4])))) for t in X] for deg in T])
assert np.max(abs(W[:4]))<1e-15 and np.min(abs(W[4:]))>1e-6
z0=np.zeros_like(y);mix=z0.copy();mix[4:6]=W[4:6]
distance=lambda a,b:int((np.max(abs(a-b),axis=1)>1e-10).sum())
assert (distance(z0,W),distance(z0,mix),distance(W,mix))==(3,2,1)
