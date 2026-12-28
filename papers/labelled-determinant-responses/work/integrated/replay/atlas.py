"""Additional observation maps in section 12. Purely mathematical controls."""
from itertools import combinations
from collections import Counter,defaultdict
def window(A,u,t):
    a=sum(t<=x<t+u for x in A)
    def c(j):return sum(x<j<=y and y-x<u for x,y in combinations(A,2))
    return a,c(t+u)-c(t)
def windows(A,B,N,widths):
    for w in widths:
        assert Counter(window(A,w,t) for t in range(1-w,N))==Counter(window(B,w,t) for t in range(1-w,N))
    R=lambda x:[tuple(window(x,w,t) for w in widths) for t in range(1-min(widths),N)]
    assert Counter(R(A))==Counter(R(B))
    return [i for i,(a,b) in enumerate(zip(R(A),R(B)),1-min(widths)) if a!=b]
assert windows([0,1,3,12,16],[0,1,3,13,16],25,[11])==[2,13]
assert windows([0,1,10,13],[0,2,11,13],16,[8,9])==[-7,-6,2,3,11]
def shell(n):
    s=0
    while n>=3:n//=3;s+=1
    return s
for length,expect in [(3,(6,6,6)),(6,(25,15,23)),(9,(52,38,29)),(12,(61,31,53))]:
    groups=defaultdict(lambda:[set(),set()])
    for seed in range(9,10009):
        k=shell(seed)
        n=seed
        w=''
        low=False
        for i in range(length):
            w+='O' if n%2 else 'E'
            n=3*n+1 if n%2 else n//2
            if n==1:break
            low|=n<3**k
        else:
            key=(k,shell(n),w[0],min(w[i:]+w[:i] for i in range(length)))
            groups[key][low].add(w)
    pairs=[(x,y) for x,y in groups.values() if x and y]
    got=len(pairs),sum(len(x|y)>1 for x,y in pairs),sum(bool(x&y) for x,y in pairs)
    print(length,got)
    assert got==expect
print("Window and cut checks passed")
import numpy as np,math,json,hashlib
from pathlib import Path
# All inputs constructed below.
S=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
def projs(n):return (np.eye(2)[None,:,:]+np.einsum('ni,ijk->njk',n,S))/2
def trace_cycle(Ps):
 a=np.eye(2,dtype=complex)
 for p in Ps:a=a@p
 return np.trace(a)
def recover(Ps,ix):
 # measured quantities only: three anchor rows, with diagonals fixed to one
 overlaps=np.einsum('aij,nji->an',Ps[ix],Ps).real
 G=2*overlaps[:,ix]-1; G=(G+G.T)/2;np.fill_diagonal(G,1)
 A=np.linalg.cholesky(G).T # A.T A = G, positive det
 z=np.trace(Ps[ix[0]]@Ps[ix[1]]@Ps[ix[2]])
 if z.imag<0:A[0,:]*=-1
 R=2*overlaps-1
 n=(A@np.linalg.solve(G,R)).T
 assert np.max(abs(np.linalg.norm(n,axis=1)-1))<1e-12
 return n, G, z
out=[]
for N in [16,32,128,512,2048]:
 t=np.arange(N)*2*np.pi/N;x=.6*np.cos(t);y=.6*np.sin(t);z=.8*np.ones(N);u=np.sqrt(1+x);v=(y+1j*z)/u;psi=np.column_stack([u,v])/np.sqrt(2);ix=[0,round(N/3),round(2*N/3)]
 for a in [psi,psi.conj()]:
  Ps=np.einsum('ni,nj->nij',a,a.conj());n,G,z=recover(Ps,ix);re=projs(n)
  src=trace_cycle(Ps);got=trace_cycle(re)
  assert abs(src-got)<1e-11
  old=np.einsum('ni,ni->n',a.conj(),np.roll(a,-1,axis=0)); phase=np.angle(np.prod(old/abs(old)))
  assert abs(np.angle(src)-phase)<1e-12
  err=0
  for i in range(0,N,128):
   q=np.einsum('aij,bji->ab',Ps[i:i+128],Ps).real;p=np.einsum('aij,bji->ab',re[i:i+128],re).real;err=max(err,float(np.max(abs(q-p))))
  assert err<1e-12
  assert abs(abs(z.imag)-np.sqrt(np.linalg.det(G))/4)<1e-14
  out.append(dict(N=N,anchor_indices=ix,pairs=3*N-6,full_pairs=N*(N-1)//2,signed_triple_im=z.imag,anchor_gram_min_eigenvalue=float(np.linalg.eigvalsh(G)[0]),phase_source=float(phase),phase_reconstructed=float(np.angle(got)),complex_trace_error=float(abs(src-got)),pair_error=err,delta_rank_guard=float(np.linalg.eigvalsh(G)[0]/4)))
# axes control and rank-2 plane real traces.
xyz=np.eye(3);Q=projs(xyz);Qm=projs(xyz*np.array([1,-1,1]));assert np.allclose([np.trace(Q[0]@Q[1]@Q[2]),np.trace(Qm[0]@Qm[1]@Qm[2])],[(1+1j)/4,(1-1j)/4])
ang=np.linspace(0,2*np.pi,64,endpoint=False);plane=projs(np.column_stack([np.cos(ang),np.zeros(len(ang)),np.sin(ang)]));assert np.max(abs(plane.imag))==0
# transport countercontrol C08 retains arbitrary phase even with identical projector inputs
p=np.diag([1,0]).astype(complex)
for eta in [0,.3,np.pi]:
 U=np.diag([np.exp(1j*eta/8),1]);assert np.allclose(U@p@U.conj().T,p);assert np.isclose(np.linalg.matrix_power(U,8)[0,0],np.exp(1j*eta))
print("Projector tests passed",len(out))
