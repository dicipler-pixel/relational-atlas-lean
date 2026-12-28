"""Independent sixth-root audit. Uses exact integer T and W with no 2n matrix."""
from pathlib import Path
import argparse, csv
from verify import source, walls
from ast import literal_eval
from collections import Counter
from math import prod
from sympy import Matrix, eye, ZZ, Poly, symbols
X=symbols('X')

def nullsize(A,p,e):
    """Eliminate invertible entries locally; divide residual by p with exact multiplicity."""
    if e==0: return 1
    mod=p**e
    A=[[int(v)%mod for v in row] for row in A]
    n=len(A)
    assert all(len(row)==n for row in A)
    j=0
    while j<n:
        pivot=next(((a,b) for a in range(j,n) for b in range(j,n) if A[a][b]%p),None)
        if not pivot:
            return p**(n-j)*nullsize([[v//p for v in row[j:]] for row in A[j:]],p,e-1)
        a,b=pivot
        A[a],A[j]=A[j],A[a]
        for row in A: row[j],row[b]=row[b],row[j]
        inv=pow(A[j][j],-1,mod)
        for a in range(j+1,n):
            fac=(inv*A[a][j])%mod
            if fac:
                A[a][j:]=[(x-fac*y)%mod for x,y in zip(A[a][j:],A[j][j:])]
        j+=1
    return 1

def basis3(A):
    """Columns spanning ker(A) mod 3. Canonical representatives 0,1,2."""
    from sympy import GF
    R=A.to_DM().convert_to(GF(3))
    return R.nullspace().to_Matrix().T.applyfunc(lambda x:x%3)

def check_lift(D,W,count):
    from sympy import GF
    A=D*W
    assert (A+A.T).is_zero_matrix
    K=basis3(A)
    k=K.cols
    B=(K.T*A*K)/3
    assert all(x.is_integer for x in B) and (B+B.T).is_zero_matrix
    r=B.to_DM().convert_to(GF(3)).rank()
    assert not r%2 and count==3**(2*k-r)
    return k,r

def audit(src,out):
    inp=[row for row in source(src) if walls(row['alexander_polynomial'])]
    stat=Counter()
    lift=Counter()
    speed=Counter()
    bests=Counter()
    older=Counter()
    with Path(out).open('w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['knot','size','order','nu','N9','fox_3','e_W','e_original','e_best','silent_or_not','k','lift_rank'])
        for row in inp:
            V=Matrix(literal_eval(row['seifert_matrix']))
            n=V.rows; D=V-V.T
            assert D.det()==1
            T=D.inv(method='DM')*V
            assert all(v.is_integer for v in T)
            W=T*T-T+eye(n)
            mult=0
            a=T.charpoly(X).as_poly()
            phi=Poly(X*X-X+1,X,domain=ZZ)
            while a.rem(phi).is_zero:
                a=a.exquo(phi); mult+=1
            if mult!=2:continue
            nu=(n-W.to_DM().rank())//2
            assert nu in (1,2)
            K=W.to_DM().nullspace().to_Matrix().T
            assert K.cols==2*nu and (W*K).is_zero_matrix
            if nu==1:
                status='silent'
            else:
                # b=(T-I)v + omega v spans the complex kernel from each rational W-kernel vector v.
                # Restrict iD. The sign of its 2x2 determinant decides silence.
                A=(T-eye(n))*K
                L=K.T*D*K
                R=A.T*D*K
                # b^*D b = A^tDA + K^tDK + K^tDA + omega(A^tDK + K^tDA) 
                U=A.T*D*A+L-R.T
                J=R+R.T
                assert (U+U.T+J).is_zero_matrix
                # omega^2=omega-1
                from itertools import combinations
                detsigns=set()
                for pair in combinations(range(2*nu),2):
                    u,j=U.extract(pair,pair),J.extract(pair,pair)
                    re=u.det()-j.det()
                    im=(u+j).det()-u.det()
                    assert im==0
                    if re!=0:detsigns.add(1 if re>0 else -1)
                assert len(detsigns)==1
                status='silent' if detsigns.pop()>0 else 'jump'
            count=nullsize(W.tolist(),3,2)
            fox=3*nullsize((V+V.T).tolist(),3,1)
            stat[count,nu,status]+=1
            k,r=check_lift(D,W,count)
            if row['name']=='12a_298':
                A=D*W
                u=Matrix([0,1,1,0,0,1,0,0])
                v=Matrix([1,0,-1,0,0,0,1,0])
                assert all(x%3==0 for x in [*(A*u),*(A*v)])
                assert (u.T*A*v)[0]==3
            lift[nu,fox,k,r]+=1
            def bound(X,size):
                H=prod(sorted((sum(x*x for x in r) for r in X.tolist()),reverse=True)[:size])
                e=1
                while 3**(4*e)<=H:e+=1
                return e
            ew=bound(W,n-2)
            # Recompute the original bound from its row lengths only.
            norms=[]
            for i in range(n):
                norms.extend((sum(v*v for v in V[:,i])+sum(v*v for v in V[i,:]),
                    sum(v*v for v in V[i,:])+sum(v*v for v in D[i,:])))
            H=prod(sorted(norms)[2:])
            ec=1
            while 3**(4*ec)<=H:ec+=1
            best=min(ew,ec)
            assert (nu==1)==(nullsize(W.tolist(),3,best)<3**(4*best))
            older[ec]+=1
            speed[ew,ec]+=1
            bests[best]+=1
            w.writerow([row['name'],n,mult,nu,count,fox,ew,ec,best,status,k,r])
    assert len(inp)==697 and sum(stat.values())==524
    print('all repeated-root matrices',len(inp),'sixth doubles',sum(stat.values()))
    print('table',sorted(stat.items()))
    print('lift rank',sorted(lift.items()))
    print('old exponents',min(older),max(older))
    print('reduced exponents',min(i for i,j in speed),max(i for i,j in speed))
    print('changed bound',Counter({k:sum(c for (i,j),c in speed.items() if ((i>j)-(i<j))==k) for k in (-1,0,1)}))

    print('best exponents',min(bests),max(bests))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--subset',type=Path)
    parser.add_argument('--output',type=Path,default=Path('reduced-sixth.csv'))
    args=parser.parse_args()
    audit(args.subset,args.output)
