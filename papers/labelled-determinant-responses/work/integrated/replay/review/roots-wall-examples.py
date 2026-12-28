"""Direct symbolic checks of manuscript examples, no previous classification labels."""
import csv,sys,ast
from pathlib import Path
import sympy as s
import database_knotinfo as db
from hashlib import sha256
source=Path(db.__file__).parent/'csv_data/knotinfo_data_complete.csv'
assert sha256(source.read_bytes()).hexdigest()=='ed4447ff81dc50e2561764760d631356186c34e2dd35f89cc84e0a4d8fedd3d0'
t,x,y,h=s.symbols('t x y h')
w=(1+s.sqrt(-3))/2
H={'10_99':[(4,1),(2,-8),(0,-1216)],'13a_1662':[(4,-8),(1,512),(0,6400)]}
D={'10_62':(1,1),'11n_76':(2,0),'13n_959':(1,-1),'8_18':(2,0),'11n_164':(2,-2),'12n_388':(1,1)}
with source.open() as f:
    rows=csv.DictReader(f,delimiter='|');next(rows)
    for r in rows:
        k=r['name']
        if k not in H and k not in D: continue
        V=s.Matrix(ast.literal_eval(r['seifert_matrix']))
        S,Q=V+V.T,V-V.T
        P=s.Poly((-S-x*Q).charpoly(y).as_expr(),y)
        coeff=[]
        for i in range(3):
            z=s.Poly(P.nth(i),x)
            assert all(e[0]%2==0 for e in z.monoms())
            a=s.Poly(sum(c*(-3-h)**(e[0]//2) for e,c in z.terms()),h)
            coeff.append((a.monoms()[-1][0],a.coeffs()[-1]))
        if k in H:
            print(k,coeff)
            assert coeff==H[k]
        else:
            M=(S-s.sqrt(-3)*Q).expand()
            U=s.Matrix.hstack(*M.nullspace()).applyfunc(s.simplify)
            C=(s.I*U.H*Q*U).applyfunc(s.simplify)
            assert U.cols==D[k][0]
            if U.cols==1:
                assert C[0,0]==0
                b=U[:,0]
                u,pars=M.gauss_jordan_solve(Q*b)
                c=s.simplify((b.H*Q*u)[0])
                assert s.sign(c)==D[k][1]
                print(k,'one-level quadratic term',c)
            else:
                det=s.simplify(C.det());tr=s.simplify(C.trace())
                assert (0 if det<0 else 2*s.sign(tr))==D[k][1]
                print(k,'two-level crossing form (det, trace)',det,tr)
            if k in ['10_62','11n_76','13n_959']:
                delta=s.factor((t*V-V.T).det(method='domain-ge'))
                assert s.simplify(delta/t**((V.rows-8)//2)-s.cyclotomic_poly(6,t)**2*s.cyclotomic_poly(10,t))==0

